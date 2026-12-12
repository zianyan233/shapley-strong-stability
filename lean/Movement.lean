import ShapleyValue
open Finset
open scoped Classical
noncomputable section
namespace Hed

variable {A : Type} [Fintype A]
abbrev Pay (A : Type) := A → Finset A → ℤ
abbrev Pref (A : Type) := A → Finset A → Finset A → Prop

def cell (P : Setoid A) (i : A) : Finset A := univ.filter (P.r i)

@[simp] theorem in_cell {P : Setoid A} {i j : A} : j ∈ cell P i ↔ P.r i j := by
  simp [cell]

@[simp] theorem self_cell (P : Setoid A) (i : A) : i ∈ cell P i :=
  in_cell.mpr (P.iseqv.refl i)

theorem cell_eq {P : Setoid A} {i j : A} (h : j ∈ cell P i) : cell P j = cell P i := by
  have r := in_cell.mp h
  ext k
  simp only [in_cell]
  exact ⟨P.iseqv.trans r, P.iseqv.trans (P.iseqv.symm r)⟩

theorem cell_symm {P : Setoid A} {i j : A} (h : j ∈ cell P i) : i ∈ cell P j :=
  in_cell.mpr (P.iseqv.symm (in_cell.mp h))

/-- Outside the deviators the equivalence relation cannot change in either direction. -/
def Keeps (P Q : Setoid A) (H : Finset A) :=
  ∀ i ∉ H, ∀ j ∉ H, (j ∈ cell P i ↔ j ∈ cell Q i)

/-- The destination partition and set of movers in Definition 7. -/
def Resists (r : Pref A) (P : Setoid A) :=
  ∀ (Q : Setoid A) (H : Finset A), Q ≠ P → H.Nonempty → Keeps P Q H →
    (∀ i ∈ H, r i (cell P i) (cell Q i)) → False

def Stable (u : Pay A) := Resists (fun i S T => u i S < u i T)

/-- Strict comparison of the two *rational* Shapley values by cross multiplication. -/
def ShStable (v : Finset A → ℤ) := Resists (fun i S T =>
  (T.card.factorial : ℤ) * shapNum v i S <
    (S.card.factorial : ℤ) * shapNum v i T)

theorem sh_iff (p : Finset A → ℤ) (P : Setoid A) :
    ShStable (worth p) P ↔ Stable (gain p) P := by
  have h (i : A) (Q : Setoid A) :
      ((cell Q i).card.factorial : ℤ) * shapNum (worth p) i (cell P i) <
        ((cell P i).card.factorial : ℤ) * shapNum (worth p) i (cell Q i) ↔
        gain p i (cell P i) < gain p i (cell Q i) := by
    rw [shapley_exact p (self_cell P i), shapley_exact p (self_cell Q i),
      ← mul_assoc, ← mul_assoc, mul_comm (((cell Q i).card.factorial : ℤ))]
    have a : 0 < ((cell P i).card.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos _
    have b : 0 < ((cell Q i).card.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos _
    exact mul_lt_mul_iff_of_pos_left (mul_pos a b)
  simp only [ShStable, Stable, Resists, h]

theorem defend {u : Pay A} {P : Setoid A} (hp : Stable u P)
    {Q : Setoid A} {H : Finset A} (hn : H.Nonempty) (hk : Keeps P Q H)
    (hg : ∀ i ∈ H, u i (cell P i) < u i (cell Q i)) : False := by
  refine hp Q H ?_ hn hk hg
  rintro rfl
  obtain ⟨i,hi⟩ := hn
  exact (lt_irrefl _ (hg i hi))

def gather (P : Setoid A) (S : Finset A) : Setoid A where
  r i j := (i ∈ S ∧ j ∈ S) ∨ (i ∉ S ∧ j ∉ S ∧ P.r i j)
  iseqv := by
    constructor
    · intro i
      by_cases h : i ∈ S
      · exact .inl ⟨h,h⟩
      · exact .inr ⟨h,h,P.iseqv.refl _⟩
    · rintro i j (⟨a,b⟩|⟨a,b,c⟩)
      · exact .inl ⟨b,a⟩
      · exact .inr ⟨b,a,P.iseqv.symm c⟩
    · rintro i j k (⟨a,b⟩|⟨a,b,c⟩) (⟨d,e⟩|⟨d,e,f⟩)
      · exact .inl ⟨a,e⟩
      · exact False.elim (d b)
      · exact False.elim (b d)
      · exact .inr ⟨a,e,P.iseqv.trans c f⟩

theorem gather_cell (P : Setoid A) {S : Finset A} {i : A} (hi : i ∈ S) :
    cell (gather P S) i = S := by
  ext j
  simp [gather,hi]

theorem no_core {u : Pay A} {P : Setoid A} (hp : Stable u P)
    {S : Finset A} (hn : S.Nonempty) (hg : ∀ i ∈ S, u i (cell P i) < u i S) : False := by
  refine defend hp (Q := gather P S) hn ?_ ?_
  · intro i hi j hj
    simp [gather,hi,hj]
  · intro i hi
    rw [gather_cell P hi]
    exact hg i hi

theorem floor_pay {u : Pay A} {P : Setoid A} (hp : Stable u P)
    (i : A) : u i {i} ≤ u i (cell P i) := by
  by_contra! h
  exact no_core hp (singleton_nonempty i) (by simpa using h)

theorem no_entry {u : Pay A} {P : Setoid A} (hp : Stable u P) (i j : A) :
    u i (insert i (cell P j)) ≤ u i (cell P i) := by
  by_contra! h
  refine defend hp (Q := gather P (insert i (cell P j))) (singleton_nonempty i) ?_ ?_
  · intro x hx y hy
    simp only [mem_singleton] at hx hy
    simp only [in_cell, gather, mem_insert, hx, hy, false_or]
    constructor
    · intro he
      by_cases q : P.r j x
      · exact .inl ⟨q, P.iseqv.trans q he⟩
      · exact .inr ⟨q,fun f => q (P.iseqv.trans f (P.iseqv.symm he)),he⟩
    · rintro (⟨a,b⟩|⟨_,_,e⟩)
      · exact P.iseqv.trans (P.iseqv.symm a) b
      · exact e
  · intro x hx
    obtain rfl := mem_singleton.mp hx
    rwa [gather_cell P (mem_insert_self _ _)]

/-- One may take *all* strictly improving players as movers. -/
theorem test (u : Pay A) (P : Setoid A) : ¬ Stable u P ↔
    ∃ Q : Setoid A, (∃ i, u i (cell P i) < u i (cell Q i)) ∧
      ∀ i, u i (cell Q i) ≤ u i (cell P i) → ∀ j, u j (cell Q j) ≤ u j (cell P j) →
        (j ∈ cell P i ↔ j ∈ cell Q i) := by
  constructor
  · intro h
    unfold Stable Resists at h
    push Not at h
    obtain ⟨Q,H,_,⟨i,hi⟩,hk,hg,_⟩ := h
    exact ⟨Q,⟨i,hg i hi⟩,fun x hx y hy =>
      hk x (fun e => not_lt_of_ge hx (hg x e)) y (fun e => not_lt_of_ge hy (hg y e))⟩
  · rintro ⟨Q,⟨i,hi⟩,hk⟩ hp
    let H := univ.filter (fun j => u j (cell P j) < u j (cell Q j))
    exact defend hp (Q := Q) (H := H) ⟨i, by simp [H,hi]⟩
      (fun x hx y hy => hk x (by simpa [H] using hx) y (by simpa [H] using hy))
      (fun _ hj => (mem_filter.mp hj).2)

#print axioms sh_iff
#print axioms test
#print axioms no_core
#print axioms no_entry
end Hed
