import Mathlib

/-!
# Erdős Problem 44: Sidon Set Lower Bound (Bose–Chowla Construction)

Formalizes the √N / 2 lower bound for the maximum cardinality of a Sidon subset
of `{1, ..., N}` (for all `N ≥ 1`), using:
- `{1}` for `N < 4`;
- Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) at `Nat.sqrt N / 2`
  together with the Bose–Chowla logarithmic construction in `(GaloisField p 2)ˣ`
  for `N ≥ 4`.
-/

open Function Set Finset

namespace Erdos44

/-- A Sidon set is a set such that all pairwise sums of elements are distinct
apart from coincidences forced by commutativity of addition. -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

/-- For any `N ≥ 1`, there exists a Sidon subset `A ⊆ Finset.Icc 1 N` of size at
least `√N / 2`. -/
theorem sidon_set_lower_bound (N : ℕ) (hN : 1 ≤ N) :
    ∃ᵉ (A ⊆ Finset.Icc 1 N), IsSidon (A : Set ℕ) ∧ Real.sqrt N / 2 ≤ A.card := by
  rcases Nat.lt_or_ge N 4 with hN4 | hN4
  · refine ⟨{1}, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx, Finset.mem_Icc]
      omega
    · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ _
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hi₁ hj₁ hi₂ hj₂
      exact Or.inl ⟨hi₁.trans hj₁.symm, hi₂.trans hj₂.symm⟩
    · rw [Finset.card_singleton, Nat.cast_one]
      have h4 : (N : ℝ) ≤ 2 ^ 2 := by norm_num; exact_mod_cast hN4.le
      have := Real.sqrt_le_sqrt h4
      rw [Real.sqrt_sq (by norm_num)] at this
      linarith
  set s := Nat.sqrt N with hs
  have hs2 : 2 ≤ s := Nat.le_sqrt.2 (by omega)
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul (s / 2) (by omega)
  have := Fact.mk hp
  have hpN : p ^ 2 ≤ N := (Nat.pow_le_pow_left (by omega : p ≤ s) 2).trans (Nat.sqrt_le' N)
  have hcardF : Nat.card (GaloisField p 2) = p ^ 2 := GaloisField.card p 2 (by norm_num)
  set α := algebraMap (ZMod p) (GaloisField p 2) with hα
  obtain ⟨θ, hθ⟩ : ∃ θ : GaloisField p 2, ∀ a : ZMod p, α a ≠ θ := by
    by_contra! h
    have hle := Nat.card_le_card_of_surjective α fun θ ↦ h θ
    rw [hcardF, Nat.card_zmod] at hle
    nlinarith [hp.two_le]
  have hne : ∀ a : ZMod p, θ + α a ≠ 0 := by
    intro a h
    refine hθ (-a) ?_
    rw [map_neg]
    linear_combination -h
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField p 2)ˣ)
  have hpow : ∀ a : ZMod p, ∃ n : ℕ, g ^ n = Units.mk0 _ (hne a) := fun a ↦
    (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 (hg _))
  choose d hd using hpow
  set e : ZMod p → ℕ := fun a ↦ d a % orderOf g + 1 with he
  have hge : ∀ a, ((g ^ (e a - 1) : (GaloisField p 2)ˣ) : GaloisField p 2) = θ + α a := by
    intro a
    rw [he, Nat.add_sub_cancel, pow_mod_orderOf, hd, Units.val_mk0]
  have hα_inj : Injective α := (algebraMap (ZMod p) (GaloisField p 2)).injective
  have he_inj : Injective e := by
    intro a b hab
    have h := hge a
    rw [hab, hge b] at h
    exact hα_inj (add_left_cancel h).symm
  have hkey : ∀ a₁ a₂ b₁ b₂ : ZMod p,
      (θ + α a₁) * (θ + α a₂) = (θ + α b₁) * (θ + α b₂) →
        (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁) := by
    intro a₁ a₂ b₁ b₂ h
    by_cases hσ : a₁ + a₂ - b₁ - b₂ = 0
    · have hs' : a₂ = b₁ + b₂ - a₁ := by linear_combination hσ
      have hprod : α (a₁ * a₂) = α (b₁ * b₂) := by
        rw [map_mul, map_mul]
        have hsum : α a₁ + α a₂ = α b₁ + α b₂ := by
          rw [← map_add, ← map_add]
          congr 1
          linear_combination hσ
        linear_combination h - θ * hsum
      have hp' := hα_inj hprod
      have hz : (a₁ - b₁) * (a₁ - b₂) = 0 := by
        rw [hs'] at hp'
        linear_combination -hp'
      rcases mul_eq_zero.1 hz with h1 | h1
      · exact Or.inl ⟨by linear_combination h1, by linear_combination hs' - h1⟩
      · exact Or.inr ⟨by linear_combination h1, by linear_combination hs' - h1⟩
    · exfalso
      refine hθ ((b₁ * b₂ - a₁ * a₂) / (a₁ + a₂ - b₁ - b₂)) ?_
      have hσ' : α (a₁ + a₂ - b₁ - b₂) ≠ 0 := (map_ne_zero α).2 hσ
      rw [map_div₀, div_eq_iff hσ']
      simp only [map_sub, map_add, map_mul]
      linear_combination -h
  refine ⟨Finset.univ.image e, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨a, -, rfl⟩ := hx
    rw [Finset.mem_Icc]
    have h1 : orderOf g ≤ Nat.card (GaloisField p 2)ˣ := orderOf_le_card
    rw [Nat.card_units, hcardF] at h1
    have h2 := Nat.mod_lt (d a) (orderOf_pos g)
    have h3 : p ^ 2 - 1 ≤ N := (Nat.sub_le _ _).trans hpN
    simp only [he]
    omega
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hi₁ hj₁ hi₂ hj₂
    obtain ⟨a₁, rfl⟩ := hi₁
    obtain ⟨b₁, rfl⟩ := hj₁
    obtain ⟨a₂, rfl⟩ := hi₂
    obtain ⟨b₂, rfl⟩ := hj₂
    have hexp : (e a₁ - 1) + (e a₂ - 1) = (e b₁ - 1) + (e b₂ - 1) := by
      simp only [he] at hsum ⊢
      omega
    have hF : (θ + α a₁) * (θ + α a₂) = (θ + α b₁) * (θ + α b₂) := by
      rw [← hge, ← hge, ← hge, ← hge, ← Units.val_mul, ← Units.val_mul, ← pow_add, ← pow_add,
        hexp]
    rcases hkey a₁ a₂ b₁ b₂ hF with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
    · exact Or.inr ⟨by rw [h1], by rw [h2]⟩
  · rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, ZMod.card]
    have hsq : Real.sqrt N < s + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      exact_mod_cast Nat.lt_succ_sqrt' N
    have hps : (s : ℝ) + 1 ≤ 2 * p := by
      have : s + 1 ≤ 2 * p := by omega
      exact_mod_cast this
    linarith

end Erdos44
