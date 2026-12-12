import Pairs
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset
open scoped Classical
noncomputable section
namespace Hed.PairGame

variable {A : Type} [Fintype A] (w : A → A → ℤ) (P : Setoid A)

/-- Lost ideal row value attributable to the pair. -/
def debt (i j : A) := max (w i j) 0 - if j ∈ cell P i then w i j else 0
def loss (i : A) := ∑ j, debt w P i j
def solid (i j : A) :=
  j ∈ cell P i ∧ 0 < w i j ∧ loss w P i ≤ w i j ∧ loss w P j ≤ w i j
def barrier (i j : A) :=
  j ∉ cell P i ∧ w i j < 0 ∧ loss w P i ≤ -w i j ∧ loss w P j ≤ -w i j
def chain := Relation.ReflTransGen (solid w P)

/-- Every missed pair is held in place by a solid chain, or by
two such chains separated by a barrier. -/
def Witness : Prop :=
  ∀ i j, 0 < debt w P i j → chain w P i j ∨
    ∃ s t, chain w P i s ∧ chain w P j t ∧ barrier w P s t

theorem nonneg_debt (i j : A) : 0 ≤ debt w P i j := by
  unfold debt
  split <;> omega

theorem body (i : A) : loss w P i = (∑ j, max (w i j) 0) - pairScore w i (cell P i) := by
  unfold loss debt pairScore
  rw [sum_sub_distrib,← sum_filter]
  simp [cell]

theorem incident (i j : A) : debt w P i j ≤ loss w P i :=
  single_le_sum (s := univ) (fun k _ => nonneg_debt w P i k) (mem_univ j)

variable {w P} {Q : Setoid A} {H : Finset A}

theorem changed (sym : ∀ i j, w i j = w j i) (hk : Keeps P Q H)
    (hg : ∀ i ∈ H, pairScore w i (cell P i) < pairScore w i (cell Q i))
    {i j : A} (h : ¬ (j ∈ cell P i ↔ j ∈ cell Q i)) :
    debt w Q i j < loss w P i ∨ debt w Q i j < loss w P j := by
  have drop (t : A) (ht : t ∈ H) : loss w Q t < loss w P t := by
    rw [body,body]
    exact sub_lt_sub_left (hg t ht) _
  by_cases hi : i ∈ H
  · exact .inl ((incident w Q i j).trans_lt (drop i hi))
  have hj : j ∈ H := by
    by_contra hj
    exact h (hk i hi j hj)
  have e : debt w Q i j = debt w Q j i := by
    unfold debt
    rw [sym i j]
    simp only [show j ∈ cell Q i ↔ i ∈ cell Q j from ⟨cell_symm,cell_symm⟩]
  rw [e]
  exact .inr ((incident w Q j i).trans_lt (drop j hj))

theorem bridge (sym : ∀ i j, w i j = w j i) (hk : Keeps P Q H)
    (hg : ∀ i ∈ H, pairScore w i (cell P i) < pairScore w i (cell Q i))
    {i j : A} (p : chain w P i j) : P.r i j ∧ Q.r i j := by
  induction p with
  | refl => exact ⟨P.iseqv.refl _,Q.iseqv.refl _⟩
  | @tail x y path step ih =>
    obtain ⟨h,hw,hx,hy⟩ := step
    refine ⟨P.iseqv.trans ih.1 (in_cell.mp h), Q.iseqv.trans ih.2 (in_cell.mp ?_)⟩
    by_contra hn
    have a := changed sym hk hg (i := x) (j := y) (fun e => hn (e.mp h))
    rw [debt,if_neg hn,max_eq_left hw.le, sub_zero] at a
    omega

theorem certified (sym : ∀ i j, w i j = w j i) (p : Witness w P) :
    Stable (pairScore w) P := by
  intro Q H _ h hk hg
  have safe (i j : A) (h : 0 < debt w P i j) : j ∈ cell P i ↔ j ∈ cell Q i := by
    rcases p i j h with path|⟨x,y,px,py,s,hw,hx,hy⟩
    · obtain ⟨a,b⟩ := bridge sym hk hg path
      exact iff_of_true (in_cell.mpr a) (in_cell.mpr b)
    obtain ⟨a,b⟩ := bridge sym hk hg px
    obtain ⟨c,d⟩ := bridge sym hk hg py
    have hn : y ∉ cell Q x := by
      intro he
      have a' := changed sym hk hg (i := x) (j := y) (fun e => s (e.mpr he))
      rw [debt,if_pos he,max_eq_right hw.le,zero_sub] at a'
      omega
    exact iff_of_false
      (fun e => s (in_cell.mpr (P.iseqv.trans (P.iseqv.symm a)
        (P.iseqv.trans (in_cell.mp e) c))))
      (fun e => hn (in_cell.mpr (Q.iseqv.trans (Q.iseqv.symm b)
        (Q.iseqv.trans (in_cell.mp e) d))))
  obtain ⟨i,hi⟩ := h
  have hl : loss w P i ≤ loss w Q i := by
    refine sum_le_sum ?_
    intro j _
    by_cases he : 0 < debt w P i j
    · simp only [debt,safe i j he,le_refl]
    exact (le_of_not_gt he).trans (nonneg_debt w Q i j)
  rw [body,body] at hl
  exact (not_le_of_gt (sub_lt_sub_left (hg i hi) _)) hl

theorem sign_certificate (sym : ∀ i j, w i j = w j i)
    (diag : ∀ i, w i i = 0) (p : Witness w P) :
    ShStable (pairTU w) P := (pair_iff w sym diag _).mpr (certified sym p)

#print axioms bridge
#print axioms certified
#print axioms sign_certificate
end Hed.PairGame
