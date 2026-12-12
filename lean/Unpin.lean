import Divide
open Finset
open scoped Classical
noncomputable section
namespace Hed.PairGame
open Node
variable {X T : Type} [Fintype X] [Fintype T]
variable {D : Test X T} {S : Finset (Node X T)} {P Q : Setoid (Node X T)}
variable {q : Option T} {x : X}

def Held (D : Test X T) (v : X → Bool) (q : Option T) := ∃ x, q = D.forbid v x
def Free (D : Test X T) (P : Setoid (Node X T)) (v : X → Bool) :=
  ∀ r, ¬ Held D v r → ∀ x, pin x ∉ cell P (key r)

theorem assign (hv : D.valid P) : ∃ v, Free D P v := by
  have h (x : X) : ∃ d, ∀ r, key r ∈ cell P (pin x) → r = some (D.bit (x,d)) := by
    rcases pin_set (hv _) (self_cell P (pin x)) with e|⟨d,e⟩
    · exact ⟨false,fun _ hi => by simp [e] at hi⟩
    · exact ⟨d,fun _ hi => by simpa [e] using hi⟩
  choose d hd using h
  refine ⟨fun x => !(d x),fun r hr x hx => hr ⟨x,?_⟩⟩
  simpa [Test.forbid] using hd x r (cell_symm hx)

def fresh (R : Finset T) : Finset (Node X T) :=
  insert a (insert b (R.image (fun t => key (some t))))

omit [Fintype X] [Fintype T] in
theorem fresh_clean {R : Finset T} (h : D.clique R) : D.clean (fresh R) := by
  intro i hi j hj
  simp only [fresh,mem_insert,mem_image] at hi hj
  rcases hi with rfl|rfl|⟨s,hs,rfl⟩ <;> rcases hj with rfl|rfl|⟨t,ht,rfl⟩
  all_goals first | trivial | exact h _ hs _ ht

omit [Fintype X] in
theorem fresh_keys (R : Finset T) : realKeys (fresh (X := X) R) = R := by
  ext t
  simp [fresh]

omit [Fintype X] in
theorem real_clique (hs : D.clean S) : D.clique (realKeys S) :=
  fun _ hx _ hy => hs _ (real_member.mp hx) _ (real_member.mp hy)

theorem no_escape {v : X → Bool} (hp : Stable D.sc P) (hv : Free D P v) : D.win v := by
  rintro ⟨R,hr,hl,hf⟩
  have h := fresh_clean hr
  have hx := clean_stable hp
  have he := stable_apart hp
  have hy := fund_stable hp
  obtain ⟨ha,hb⟩ := isolates hx hy he
  have h₁ : a ∈ fresh (X := X) R := by simp [fresh]
  have h₂ : b ∈ fresh (X := X) R := by simp [fresh]
  have hg := large_gain h h₁ h₂ (by rwa [fresh_keys])
  refine no_core hp (S := fresh R) ⟨_,h₁⟩ ?_
  intro i hi
  simp only [fresh,mem_insert,mem_image] at hi
  rcases hi with rfl|rfl|⟨t,ht,rfl⟩
  · rw [ha,D.alone]; exact hg.1
  · rw [hb,D.alone]; exact hg.2
  · have hn : ¬ Held D v (some t) := by
      rintro ⟨x,hh⟩
      exact hf x ((Option.some.inj hh) ▸ ht)
    have ht' : key (some t) ∈ fresh (X := X) R := by
      apply real_member.mp
      rwa [fresh_keys]
    have hz : key none ∉ fresh (X := X) R := by simp [fresh]
    rw [unmatched_pay hx hy he (hv _ hn),bare_real h (bare_a h h₁) ht', if_neg hz,
      fee,if_pos h₁,if_pos h₂,Test.rent]
    omega

theorem extract (hp : Stable D.sc P) : ∃ v, D.win v := by
  obtain ⟨v,hv⟩ := assign (clean_stable hp)
  exact ⟨v,no_escape hp hv⟩

#print axioms no_escape
#print axioms extract
end Hed.PairGame
