import Pairs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset
open scoped Classical
noncomputable section
namespace Hed.PairGame

/-- Clique obstruction with two mutually incompatible choices per primary variable. -/
structure Test (X T : Type) where
  edge : T → T → Prop
  reflex : ∀ i, edge i i
  flip : ∀ i j, edge i j → edge j i
  bit : X × Bool → T
  inject : Function.Injective bit
  conflict : ∀ x, ¬ edge (bit (x,true)) (bit (x,false))
  k : ℕ
  low : 2 ≤ k

inductive Node (X T : Type)
  | a | b
  | key : Option T → Node X T
  | pal : Option T → Node X T
  | pin : X → Node X T
  deriving Fintype

open Node
variable {X T : Type} [Fintype X] [Fintype T]

def Test.tag (D : Test X T) (x : X) (q : Option T) := ∃ b, q = some (D.bit (x,b))
def Test.forbid (D : Test X T) (v : X → Bool) (x : X) := some (D.bit (x,!(v x)))

def Test.clique (D : Test X T) (R : Finset T) :=
  ∀ s ∈ R, ∀ t ∈ R, D.edge s t
def Test.win (D : Test X T) (v : X → Bool) :=
  ¬ ∃ R, D.clique R ∧ D.k ≤ R.card ∧ ∀ x, D.bit (x,!(v x)) ∉ R

def Test.ok (D : Test X T) : Node X T → Node X T → Prop
  | a,a | a,b | b,a | b,b | a,key _ | b,key _ | key _,a | key _,b => True
  | key (some i), key (some j) => D.edge i j
  | key none,key _ | key _,key none => True
  | pal q,key t | key t,pal q => q = t
  | pin x,key q | key q,pin x => D.tag x q
  | pin x,pin y => x = y
  | pal q,pal t => q = t
  | _,_ => False

def Test.clean (D : Test X T) (S : Finset (Node X T)) :=
  ∀ i ∈ S, ∀ j ∈ S, D.ok i j

def Test.W (_ : Test X T) : ℤ := 2 * (Fintype.card T : ℤ) + 2
def Test.R (D : Test X T) : ℤ := 2 * D.W + 1
def Test.M (D : Test X T) : ℤ := (Fintype.card (Node X T) : ℤ) * D.R + 1
def Test.rent (D : Test X T) : Option T → ℤ
  | none => D.W + 1
  | some _ => 2 * D.W - 1

def Test.raw (D : Test X T) : Node X T → Node X T → ℤ
  | a,b | b,a => 1 - D.k * D.W
  | a,key _ | b,key _ | key _,a | key _,b => D.W
  | key (some _),key none | key none,key (some _) => -2
  | pal q,key _ | key _,pal q => D.rent q
  | pin _,key _ | key _,pin _ => D.R
  | _,_ => 0

def Test.wt (D : Test X T) (i j : Node X T) : ℤ := if D.ok i j then D.raw i j else -D.M
abbrev Test.sc (D : Test X T) := pairScore D.wt
abbrev Test.tu (D : Test X T) := pairTU D.wt
def Test.valid (D : Test X T) (P : Setoid (Node X T)) :=
  ∀ i, D.clean (cell P i)
def Test.funded (D : Test X T) (P : Setoid (Node X T)) :=
  ∀ q, D.rent q ≤ D.sc (key q) (cell P (key q))

variable (D : Test X T)
omit [Fintype X] [Fintype T] in
theorem Test.ok_refl (i : Node X T) : D.ok i i := by
  cases i with
  | key q => cases q <;> simp [ok, D.reflex]
  | _ => simp [ok]

omit [Fintype X] [Fintype T] in
theorem Test.ok_swap (i j : Node X T) : D.ok i j ↔ D.ok j i := by
  have he (s t : T) : D.edge s t ↔ D.edge t s := ⟨D.flip s t, D.flip t s⟩
  cases i <;> cases j <;> simp [ok,eq_comm]
  rename_i u v
  cases u <;> cases v <;> simp [he]

theorem Test.sym (i j : Node X T) : D.wt i j = D.wt j i := by
  have h : D.raw i j = D.raw j i := by
    cases i <;> cases j <;> simp [raw]
    all_goals rename_i u v; cases u <;> cases v <;> rfl
  unfold Test.wt
  rw [D.ok_swap i j,h]

@[simp] theorem Test.zero (i : Node X T) : D.wt i i = 0 := by
  unfold Test.wt
  rw [if_pos (D.ok_refl i)]
  cases i with
  | key q => cases q <;> rfl
  | _ => rfl

@[simp] theorem Test.alone (i : Node X T) : D.sc i {i} = 0 := by simp [sc,pairScore]

omit [Fintype X] in
theorem Test.big : 2 ≤ D.W := by unfold Test.W; omega

omit [Fintype X] in
theorem Test.fees (q : Option T) : D.W < D.rent q ∧ D.rent q < D.R := by
  have h := D.big
  cases q <;> simp only [Test.rent, Test.R] <;> omega

theorem Test.cap (i j : Node X T) : D.wt i j ≤ D.R := by
  have hw := D.big
  have hr : 1 ≤ D.R := by unfold Test.R; omega
  have hk : 0 ≤ (D.k : ℤ) * D.W := mul_nonneg (by omega) (by omega)
  unfold Test.wt
  split
  · cases i <;> cases j <;> simp only [Test.raw]
    all_goals first | exact (D.fees _).2.le | exact le_refl _ | (unfold Test.R; omega) | skip
    all_goals rename_i u v _; cases u <;> cases v <;> simp <;> omega
  · have h := mul_nonneg (show (0 : ℤ) ≤ Fintype.card (Node X T) by omega)
      (show 0 ≤ D.R by omega)
    unfold Test.M
    omega

variable {D} {S : Finset (Node X T)} {i j : Node X T}

theorem bad_pay (hj : j ∈ S) (bad : ¬ D.ok i j) : D.sc i S < 0 := by
  have h : (∑ k ∈ S.erase j, D.wt i k) ≤ (Fintype.card (Node X T) : ℤ) * D.R := by
    refine (sum_le_sum (s := S.erase j) (fun k _ => D.cap i k)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right
    · exact_mod_cast card_le_univ _
    · have := D.big; unfold Test.R; omega
  unfold Test.sc pairScore
  rw [← sum_erase_add S _ hj]
  have ht : D.wt i j = -D.M := if_neg bad
  rw [ht]
  unfold Test.M
  omega

theorem clean_pay (h : D.clean S) (hi : i ∈ S) :
    D.sc i S = ∑ j ∈ S, D.raw i j :=
  sum_congr rfl (fun j hj => if_pos (h i hi j hj))

theorem clean_stable {P : Setoid (Node X T)} (hp : Stable D.sc P) : D.valid P := by
  intro i j hj k hk
  by_contra h
  have le := floor_pay hp j
  rw [D.alone,cell_eq hj] at le
  exact not_lt_of_ge le (bad_pay hk h)

theorem clean_move {P Q : Setoid (Node X T)} {H : Finset (Node X T)}
    (v : D.valid P) (nz : ∀ i, 0 ≤ D.sc i (cell P i)) (hk : Keeps P Q H)
    (hg : ∀ i ∈ H, D.sc i (cell P i) < D.sc i (cell Q i)) : D.valid Q := by
  intro i j hj k hm
  by_contra h
  have stop (t : Node X T) (ht : t ∈ cell Q i)
      (lt : D.sc t (cell Q i) < 0) : t ∉ H := by
    rw [← cell_eq ht] at lt
    exact fun hh => (not_lt_of_ge (nz t)) ((hg t hh).trans lt)
  have js := stop _ hj (bad_pay hm h)
  have ks := stop _ hm (bad_pay hj (fun e => h ((D.ok_swap _ _).mpr e)))
  exact h (v j j (self_cell _ _) k ((hk j js k ks).mpr (by rwa [cell_eq hj])))

#print axioms bad_pay
#print axioms clean_stable
#print axioms clean_move
end Hed.PairGame
