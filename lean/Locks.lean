import Unpin
open Finset
open scoped Classical
noncomputable section
namespace Hed.PairGame
open Node
variable {X T : Type} [Fintype X] [Fintype T]
variable {D : Test X T} {S : Finset (Node X T)} {P Q : Setoid (Node X T)}
variable {q : Option T} {x : X}

variable {v : X → Bool}

def group (D : Test X T) (v : X → Bool) : Node X T → Node X T
  | pin x => key (D.forbid v x)
  | pal q => if Held D v q then pal q else key q
  | i => i

def initial (D : Test X T) (v : X → Bool) : Setoid (Node X T) where
  r i j := group D v i = group D v j
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

omit [Fintype X] [Fintype T] in
theorem held_pin (D : Test X T) (v : X → Bool) (x : X) :
    Held D v (D.forbid v x) := ⟨x,rfl⟩

omit [Fintype X] [Fintype T] in
theorem forbid_eq {x y : X} : D.forbid v x = D.forbid v y ↔ x = y :=
  ⟨fun h => congrArg Prod.fst (D.inject (Option.some.inj h)),fun h => h ▸ rfl⟩

theorem start_a (D : Test X T) (v : X → Bool) : cell (initial D v) a = {a} := by
  ext i
  cases i <;> simp [initial,group]
  split <;> simp

theorem start_b (D : Test X T) (v : X → Bool) : cell (initial D v) b = {b} := by
  ext i
  cases i <;> simp [initial,group]
  split <;> simp

theorem start_pin (D : Test X T) (v : X → Bool) (x : X) :
    cell (initial D v) (pin x) = {pin x,key (D.forbid v x)} := by
  ext i
  cases i <;> simp [initial,group,forbid_eq,eq_comm]
  rename_i r
  by_cases e : r = D.forbid v x
  · simp [e,held_pin]
  · split <;> simp_all

theorem start_held (h : Held D v q) : cell (initial D v) (pal q) = {pal q} := by
  ext i
  cases i <;> simp [initial,group,h]
  rename_i r
  by_cases e : r = q
  · simp [e,h]
  · split <;> simp_all [eq_comm]

theorem start_free (h : ¬ Held D v q) : cell (initial D v) (pal q) = {pal q,key q} := by
  ext i
  cases i <;> simp [initial,group,h,eq_comm]
  · rename_i r
    by_cases e : r = q
    · simp [e,h]
    · split <;> simp_all [eq_comm]
  · rename_i x
    exact fun e => h ⟨x,e⟩

theorem start_tag (D : Test X T) (v : X → Bool) (x : X) :
    cell (initial D v) (key (D.forbid v x)) = {pin x,key (D.forbid v x)} := by
  rw [cell_eq (show key (D.forbid v x) ∈ cell (initial D v) (pin x)
    from in_cell.mpr rfl),start_pin]

theorem start_unheld (h : ¬ Held D v q) : cell (initial D v) (key q) = {pal q,key q} := by
  rw [cell_eq (show key q ∈ cell (initial D v) (pal q)
    from by simp [start_free h]),start_free h]

omit [Fintype X] [Fintype T] in
theorem clean_one (D : Test X T) (i : Node X T) : D.clean {i} := by
  intro j hj k hk
  rw [mem_singleton.mp hj,mem_singleton.mp hk]
  exact D.ok_refl _

omit [Fintype X] [Fintype T] in
theorem clean_pair {i j : Node X T} (h : D.ok i j) : D.clean {i,j} := by
  intro r hr s hs
  simp only [mem_insert,mem_singleton] at hr hs
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl
  · exact D.ok_refl _
  · exact h
  · exact (D.ok_swap _ _).mpr h
  · exact D.ok_refl _

theorem start_valid (D : Test X T) (v : X → Bool) : D.valid (initial D v) := by
  intro i
  cases i with
  | a => rw [start_a]; exact clean_one _ _
  | b => rw [start_b]; exact clean_one _ _
  | key r =>
    by_cases hr : Held D v r
    · obtain ⟨x,rfl⟩ := hr
      rw [start_tag]
      exact clean_pair (show D.tag x _ from ⟨_,rfl⟩)
    · rw [start_unheld hr]
      exact clean_pair (show r = r from rfl)
  | pal r =>
    by_cases hr : Held D v r
    · rw [start_held hr]; exact clean_one _ _
    · rw [start_free hr]; exact clean_pair (show r = r from rfl)
  | pin x =>
    rw [start_pin]
    exact clean_pair (show D.tag x _ from ⟨_,rfl⟩)

theorem locked_pay (D : Test X T) (v : X → Bool) (x : X) :
    D.sc (pin x) {pin x,key (D.forbid v x)} = D.R ∧
    D.sc (key (D.forbid v x)) {pin x,key (D.forbid v x)} = D.R :=
  pin_pay D x (!(v x))

theorem start_nonneg (D : Test X T) (v : X → Bool) (i : Node X T) :
    0 ≤ D.sc i (cell (initial D v) i) := by
  have hw := D.big
  have hr : 0 < D.R := by unfold Test.R; omega
  cases i with
  | a => rw [start_a,D.alone]
  | b => rw [start_b,D.alone]
  | key r =>
    by_cases he : Held D v r
    · obtain ⟨x,rfl⟩ := he
      rw [start_tag, (locked_pay D v x).2]
      exact hr.le
    · rw [start_unheld he,(pal_pay D r).2]
      have := D.fees r
      omega
  | pal r =>
    by_cases he : Held D v r
    · rw [start_held he,D.alone]
    · rw [start_free he,(pal_pay D r).1]
      have := D.fees r
      omega
  | pin x =>
    rw [start_pin,(locked_pay D v x).1]
    exact hr.le

theorem start_clear (D : Test X T) (v : X → Bool) : Free D (initial D v) v := by
  intro r he x
  simp [start_unheld he]

#print axioms start_valid
#print axioms start_nonneg
#print axioms start_clear
end Hed.PairGame
