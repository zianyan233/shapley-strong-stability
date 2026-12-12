import Formula
open Finset
open scoped Classical
noncomputable section
namespace Hed.PairGame
open Node
variable {X T : Type} [Fintype X] [Fintype T]
variable {D : Test X T} {S : Finset (Node X T)} {P Q : Setoid (Node X T)}
variable {q : Option T} {x : X}

variable {v : X → Bool}

theorem pin_active (hp : Stable D.sc P) (x : X) :
    ∃ d, cell P (pin x) = {pin x,key (some (D.bit (x,d)))} := by
  have hv := clean_stable hp
  rcases pin_set (hv _) (self_cell P (pin x)) with e|h
  · have hn : ∀ y, pin y ∉ cell P (key (some (D.bit (x,true)))) := by
      intro y hy
      have he : D.tag y (some (D.bit (x,true))) :=
        hv _ _ hy _ (self_cell _ _)
      obtain ⟨d,hb⟩ := he
      have ex : x = y := congrArg Prod.fst (D.inject (Option.some.inj hb))
      subst y
      have := cell_symm hy
      simp [e] at this
    have ht := unmatched_pay hv (fund_stable hp) (stable_apart hp) hn
    exfalso
    refine no_core hp (S := {pin x,key (some (D.bit (x,true)))}) ⟨_,mem_insert_self _ _⟩ ?_
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · rw [e,D.alone,(pin_pay D x true).1]
      have := D.big; unfold Test.R; omega
    · rw [ht,(pin_pay D x true).2]
      exact (D.fees _).2
  · exact h

theorem normal_form (hp : Stable D.sc P) :
    ∃ v, P = initial D v := by
  choose d hd using pin_active hp
  let v : X → Bool := fun x => !(d x)
  have hx (x : X) : cell P (pin x) = {pin x,key (D.forbid v x)} := by
    simpa [Test.forbid,v] using hd x
  have hv := clean_stable hp
  have hf := fund_stable hp
  have he := stable_apart hp
  have tied (x : X) : cell P (key (D.forbid v x)) = {pin x,key (D.forbid v x)} := by
    rw [cell_eq (show key (D.forbid v x) ∈ cell P (pin x) by simp [hx x]),hx]
  have unheld (r : Option T) (hr : ¬ Held D v r) :
      cell P (key r) = {pal r,key r} := by
    rcases key_shape (hv _) (self_cell P (key r)) with h|e|⟨x,_,_,e⟩
    · obtain ⟨a',b'⟩ := need_both (hv _) h (self_cell _ _) (hf r)
      exact (apart_cell he a' b').elim
    · exact e
    · have hm : key r ∈ cell P (pin x) := cell_symm (by simp [e])
      exact (hr ⟨x,by simpa [hx x] using hm⟩).elim
  have eq (i : Node X T) : cell P i = cell (initial D v) i := by
    cases i with
    | a => rw [(isolates hv hf he).1,start_a]
    | b => rw [(isolates hv hf he).2,start_b]
    | pin x => rw [hx,start_pin]
    | key r =>
      by_cases hr : Held D v r
      · obtain ⟨x,rfl⟩ := hr; rw [tied,start_tag]
      · rw [unheld r hr,start_unheld hr]
    | pal r =>
      by_cases hr : Held D v r
      · rw [start_held hr]
        rcases pal_set (hv _) (self_cell P (pal r)) with e|e
        · exact e
        · obtain ⟨x,rfl⟩ := hr
          have h : pal (D.forbid v x) ∈ cell P (key (D.forbid v x)) :=
            cell_symm (by simp [e])
          simp [tied x] at h
      · rw [start_free hr]
        rw [cell_eq (show pal r ∈ cell P (key r) by simp [unheld r hr]),unheld r hr]
  refine ⟨v,Setoid.ext ?_⟩
  intro i j
  rw [← in_cell,← in_cell,eq i]

theorem unique_label (D : Test X T) : Function.Injective (initial D) := by
  intro v u h
  funext x
  have hm : key (D.forbid v x) ∈ cell (initial D v) (pin x) := by simp [start_pin]
  rw [h,start_pin] at hm
  have eq : D.forbid v x = D.forbid u x := by simpa using hm
  have he : (!(v x)) = (!(u x)) := congrArg Prod.snd (D.inject (Option.some.inj eq))
  simpa using he

namespace SAT
variable {Y C : Type} [Fintype C]
/-- Stable partitions count assignments to X, not satisfying extensions to Y. -/
def correspondence (φ : CNF X Y C) :
    {v : X → Bool // ∀ u, ¬ Satisfies φ v u} ≃ {P // ShStable (graph φ).tu P} :=
  Equiv.ofBijective (fun v => ⟨initial (graph φ) v, (specified_shapley φ v).mpr v.2⟩) (by
    constructor
    · intro u v h
      exact Subtype.ext (unique_label _ (congrArg Subtype.val h))
    · rintro ⟨P,h⟩
      obtain ⟨v,rfl⟩ := normal_form ((pair_iff _ (graph φ).sym (graph φ).zero P).mp h)
      exact ⟨⟨v,(specified_shapley _ _).mp h⟩,rfl⟩)

#print axioms normal_form
#print axioms unique_label
#print axioms correspondence
end SAT
end Hed.PairGame
