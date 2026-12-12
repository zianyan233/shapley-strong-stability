import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset
open scoped Classical
noncomputable section
namespace Hed

variable {A : Type}
/-- Utility extracted from a coalition potential. -/
def gain (p : Finset A → ℤ) (i : A) (S : Finset A) : ℤ :=
  p S - p (S.erase i)

/-- The TU game associated with the potential. -/
def worth (p : Finset A → ℤ) (S : Finset A) : ℤ :=
  ∑ i ∈ S, gain p i S

@[simp] theorem empty_worth (p : Finset A → ℤ) : worth p ∅ = 0 := by
  simp [worth]

/-- Closed factorial formula, with only the common positive denominator suppressed. -/
def shapNum (v : Finset A → ℤ) (i : A) (S : Finset A) : ℤ :=
  ∑ T ∈ (S.erase i).powerset,
    ((T.card.factorial : ℤ) * (S.card - T.card - 1).factorial) * (v (insert i T) - v T)

theorem exchange (R : Finset A) (f : Finset A → A → ℤ) :
    (∑ T ∈ R.powerset, ∑ j ∈ T, f T j) =
      ∑ U ∈ R.powerset, ∑ j ∈ R \ U, f (insert j U) j := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine sum_bij' (fun z _ => ⟨z.1.erase z.2, z.2⟩)
    (fun z _ => ⟨insert z.2 z.1, z.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨T,j⟩ h
    simp only [mem_sigma, mem_powerset] at h
    exact mem_sigma.mpr ⟨mem_powerset.mpr ((erase_subset _ T).trans h.1),
      mem_sdiff.mpr ⟨h.1 h.2, notMem_erase _ _⟩⟩
  · intro ⟨U,j⟩ h
    simp only [mem_sigma, mem_powerset, mem_sdiff] at h
    exact mem_sigma.mpr ⟨mem_powerset.mpr (insert_subset h.2.1 h.1), mem_insert_self _ _⟩
  · intro ⟨T,j⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]
  · intro ⟨U,j⟩ h
    simp only [mem_sigma, mem_sdiff] at h
    simp [erase_insert h.2.2]
  · intro ⟨T,j⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]

theorem tu_step (p : Finset A → ℤ) (T : Finset A) (i : A) (hi : i ∉ T) :
    worth p (insert i T) - worth p T =
    ((T.card : ℤ) + 1) * gain p i (insert i T) -
      ∑ j ∈ T, gain p i (insert i (T.erase j)) := by
  unfold worth
  rw [sum_insert hi, add_sub_assoc, ← sum_sub_distrib]
  have h : (∑ j ∈ T, (gain p j (insert i T) - gain p j T)) =
      ∑ j ∈ T, (gain p i (insert i T) - gain p i (insert i (T.erase j))) := by
    refine sum_congr rfl ?_
    intro j hj
    have hij : j ≠ i := by rintro rfl; contradiction
    have hie : i ∉ T.erase j := fun hh => hi (mem_of_mem_erase hh)
    simp only [gain, erase_insert hi, erase_insert hie, erase_insert_of_ne hij.symm]
    ring
  rw [h, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

def wt (m t : ℕ) : ℤ := (t.factorial : ℤ) * (m - t).factorial

theorem cancel_wt {m t : ℕ} (ht : t < m) :
    wt m t * (t + 1 : ℤ) = ((m - t : ℕ) : ℤ) * wt m (t+1) := by
  unfold wt
  have eq : m - t = m - (t + 1) + 1 := by omega
  rw [eq, Nat.factorial_succ, Nat.factorial_succ]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem flow (R : Finset A) (d : Finset A → ℤ) :
    (∑ T ∈ R.powerset, wt R.card T.card *
      (((T.card : ℤ)+1) * d T - ∑ j ∈ T, d (T.erase j))) =
    (((R.card+1).factorial : ℕ) : ℤ) * d R := by
  simp only [mul_sub, mul_sum, sum_sub_distrib]
  rw [exchange R (fun T j => wt R.card T.card * d (T.erase j)), ← sum_sub_distrib]
  have h (T : Finset A) (hT : T ∈ R.powerset) :
      (∑ j ∈ R \ T, wt R.card (insert j T).card * d ((insert j T).erase j)) =
      ((R.card - T.card : ℕ) : ℤ) * (wt R.card (T.card+1) * d T) := by
    rw [← card_sdiff_of_subset (mem_powerset.mp hT), ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl ?_
    intro j hj
    rw [card_insert_of_notMem (mem_sdiff.mp hj).2, erase_insert (mem_sdiff.mp hj).2]
  rw [sum_eq_single R]
  · rw [h _ (mem_powerset.mpr (Subset.rfl)), Nat.sub_self]
    simp only [wt, Nat.sub_self, Nat.factorial_zero, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    ring
  · intro T hT hn
    rw [h _ hT, ← mul_assoc, cancel_wt (card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hT, hn⟩)), mul_assoc, sub_self]
  · exact fun hf => (hf (mem_powerset.mpr Subset.rfl)).elim

/-- Shapley on *every* restriction, not just on the grand coalition. -/
theorem shapley_exact (p : Finset A → ℤ) {i : A} {S : Finset A} (hi : i ∈ S) :
    shapNum (worth p) i S = (S.card.factorial : ℤ) * gain p i S := by
  let R := S.erase i
  have hR : insert i R = S := insert_erase hi
  have hn : S.card = R.card+1 := by
    calc
      _ = (insert i R).card := congrArg card hR.symm
      _ = _ := card_insert_of_notMem (notMem_erase _ _)
  unfold shapNum
  rw [hn]
  have he := flow R (fun T => gain p i (insert i T))
  rw [hR] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl ?_
  intro T hT
  have h : i ∉ T := fun ht => (notMem_erase _ _) (mem_powerset.mp hT ht)
  rw [tu_step p T i h, show R.card + 1 - T.card - 1 = R.card - T.card by omega]
  rfl

#print axioms shapley_exact
end Hed
