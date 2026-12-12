import Movement
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
open Finset
open scoped Classical
noncomputable section
namespace Hed
namespace PairGame
variable {A : Type}

def pairScore (w : A → A → ℤ) (i : A) (S : Finset A) := ∑ j ∈ S, w i j
def pairTU (w : A → A → ℤ) (S : Finset A) := ∑ i ∈ S, pairScore w i S

@[simp] theorem empty_tu (w : A → A → ℤ) : pairTU w ∅ = 0 := by simp [pairTU]

theorem double_marginal (w : A → A → ℤ) (sym : ∀ i j, w i j = w j i)
    (diag : ∀ i, w i i = 0) {i : A} {S : Finset A} (hi : i ∈ S) :
    gain (pairTU w) i S = 2 * pairScore w i S := by
  have h (j : A) : pairScore w j S - pairScore w j (S.erase i) = w i j := by
    unfold pairScore
    rw [← sum_erase_add S _ hi,sym j i]
    ring
  unfold gain pairTU
  rw [← add_sum_erase S _ hi, add_sub_assoc, ← sum_sub_distrib]
  simp only [h]
  have he := sum_erase_add S (w i) hi
  rw [diag, add_zero] at he
  rw [he]
  unfold pairScore
  ring

theorem pair_formula (w : A → A → ℤ) (sym : ∀ i j, w i j = w j i)
    (diag : ∀ i, w i i = 0) {i : A} {S : Finset A} (hi : i ∈ S) :
    shapNum (pairTU w) i S = (S.card.factorial : ℤ) * pairScore w i S := by
  have hv (T : Finset A) : worth (pairTU w) T = 2 * pairTU w T := by
    unfold worth pairTU
    rw [mul_sum]
    exact sum_congr rfl (fun _ h => double_marginal w sym diag h)
  have hs : shapNum (worth (pairTU w)) i S = 2 * shapNum (pairTU w) i S := by
    unfold shapNum
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro T _
    rw [hv,hv]
    ring
  rw [shapley_exact _ hi, double_marginal w sym diag hi] at hs
  linarith

theorem pair_iff [Fintype A] (w : A → A → ℤ) (sym : ∀ i j, w i j = w j i)
    (diag : ∀ i, w i i = 0) (P : Setoid A) :
    ShStable (pairTU w) P ↔ Stable (pairScore w) P := by
  have h (i : A) (Q : Setoid A) :
      ((cell Q i).card.factorial : ℤ) * shapNum (pairTU w) i (cell P i) <
        ((cell P i).card.factorial : ℤ) * shapNum (pairTU w) i (cell Q i) ↔
        pairScore w i (cell P i) < pairScore w i (cell Q i) := by
    rw [pair_formula w sym diag (self_cell P i), pair_formula w sym diag (self_cell Q i),
      ← mul_assoc, ← mul_assoc, mul_comm (((cell Q i).card.factorial : ℤ))]
    have a : 0 < ((cell P i).card.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos _
    have b : 0 < ((cell Q i).card.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos _
    exact mul_lt_mul_iff_of_pos_left (mul_pos a b)
  simp only [ShStable, Stable, Resists, h]

#print axioms pair_formula
#print axioms pair_iff
end PairGame
end Hed
