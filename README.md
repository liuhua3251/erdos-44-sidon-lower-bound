# Erdős Problem 44: Sidon Set Lower Bound

A standalone Lean 4 (`v4.33.1`) formalization proving `Erdos44.sidon_set_lower_bound`:
for every positive integer $N \ge 1$, there exists a Sidon subset
$A \subseteq \{1, \dots, N\}$ with $|A| \ge \sqrt{N} / 2$.

- `N < 4`: uses the singleton `{1}`.
- `N ≥ 4`: chooses a prime $p \in (\lfloor \sqrt{N} \rfloor / 2, \lfloor \sqrt{N} \rfloor]$ via Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) and embeds $\mathbb{F}_p$ into $\{1, \dots, p^2 - 1\}$ via the Bose–Chowla logarithmic map $\theta + a = g^{d_a}$ in $\mathbb{F}_{p^2}^\times$.

Built and verified with zero `sorry` on `leanprover/lean4:v4.33.1` and Mathlib `v4.33.1`.
