import Backups
open Finset
open scoped Classical
noncomputable section
namespace Hed.PairGame
open Node
variable {X T : Type} [Fintype X] [Fintype T]
variable {D : Test X T} {S : Finset (Node X T)} {P Q : Setoid (Node X T)}
variable {q : Option T} {x : X}

def realKeys (S : Finset (Node X T)) : Finset T :=
  univ.filter (fun t => key (some t) ∈ S)

omit [Fintype X] in
@[simp] theorem real_member {t : T} : t ∈ realKeys S ↔ key (some t) ∈ S := by
  simp [realKeys]

def fee (D : Test X T) (S : Finset (Node X T)) :=
  (if a ∈ S then D.W else 0) + (if b ∈ S then D.W else 0)

omit [Fintype X] in
theorem bare_tally (h : bare S) (f : Node X T → ℤ) :
    (∑ j ∈ S, f j) = (if a ∈ S then f a else 0) + (if b ∈ S then f b else 0) +
      (if key none ∈ S then f (key none) else 0) + (∑ t ∈ realKeys S, f (key (some t))) := by
  have e : (∑ j ∈ S, f j) = ∑ j ∈ S, ((if j = a then f a else 0) +
      (if j = b then f b else 0) + (if j = key none then f (key none) else 0) +
      ∑ t ∈ realKeys S, if j = key (some t) then f (key (some t)) else 0) := by
    apply sum_congr rfl
    intro j hj
    cases j with
    | pal r => exact (h.1 r hj).elim
    | pin x => exact (h.2 x hj).elim
    | key u => cases u <;> simp [hj]
    | _ => simp
  rw [e]
  simp only [sum_add_distrib, sum_ite_eq']
  rw [sum_comm]
  congr 1
  exact sum_congr rfl (fun _ ht => by rw [sum_ite_eq',if_pos (real_member.mp ht)])

theorem bare_real {t : T} (hs : D.clean S) (h : bare S) (ht : key (some t) ∈ S) :
    D.sc (key (some t)) S = fee D S + (if key none ∈ S then -2 else 0) := by
  rw [clean_pay hs ht,bare_tally h]
  simp [Test.raw,fee]

theorem bare_extra (hs : D.clean S) (h : bare S) (ht : key none ∈ S) :
    D.sc (key none) S = fee D S - 2 * (realKeys S).card := by
  rw [clean_pay hs ht,bare_tally h]
  simp [Test.raw,fee]
  ring

theorem gate_left (hs : D.clean S) (ha : a ∈ S) :
    D.sc a S = (if b ∈ S then 1 - D.k * D.W else 0) +
      (if key none ∈ S then D.W else 0) + (realKeys S).card * D.W := by
  rw [clean_pay hs ha,bare_tally (bare_a hs ha)]
  simp [Test.raw]

theorem gate_right (hs : D.clean S) (hb : b ∈ S) :
    D.sc b S = (if a ∈ S then 1 - D.k * D.W else 0) +
      (if key none ∈ S then D.W else 0) + (realKeys S).card * D.W := by
  rw [clean_pay hs hb,bare_tally (bare_b hs hb)]
  simp [Test.raw]

theorem bare_cap (hs : D.clean S) (h : bare S) (hq : key q ∈ S) :
    D.sc (key q) S ≤ fee D S := by
  cases q with
  | none => rw [bare_extra hs h hq]; omega
  | some t => rw [bare_real hs h hq]; split <;> omega

theorem key_cap (hs : D.clean S) (hq : key q ∈ S) : D.sc (key q) S ≤ D.R := by
  rcases key_shape hs hq with h|e|⟨x,d,rfl,e⟩
  · refine (bare_cap hs h hq).trans ?_
    have he := D.big
    unfold fee Test.R
    split_ifs <;> omega
  · rw [e,(pal_pay D q).2]
    exact (D.fees q).2.le
  · rw [e,(pin_pay D x d).2]

theorem need_both (hs : D.clean S) (h : bare S) (hq : key q ∈ S)
    (hd : D.rent q ≤ D.sc (key q) S) : a ∈ S ∧ b ∈ S := by
  have hf := hd.trans (bare_cap hs h hq)
  have he := D.big
  have ht := (D.fees q).1
  unfold fee at hf
  split_ifs at hf <;> first | omega | exact ⟨by assumption,by assumption⟩

theorem large_gain (h : D.clean S) (ha : a ∈ S) (hb : b ∈ S) (he : D.k ≤ (realKeys S).card) :
    0 < D.sc a S ∧ 0 < D.sc b S := by
  rw [gate_left h ha,gate_right h hb,if_pos ha,if_pos hb]
  have := D.big
  have hle := mul_le_mul_of_nonneg_right (show (D.k : ℤ) ≤ (realKeys S).card by exact_mod_cast he)
    (show 0 ≤ D.W by omega)
  split <;> omega

theorem funded_gate {i : Node X T} (v : D.valid P) (f : D.funded P)
    (ha : a ∈ cell P i) (hb : b ∈ cell P i)
    (h : 0 ≤ D.sc a (cell P i) ∨ 0 ≤ D.sc b (cell P i)) :
    key none ∉ cell P i ∧ D.k ≤ (realKeys (cell P i)).card := by
  rw [gate_left (v i) ha,gate_right (v i) hb,if_pos ha,if_pos hb] at h
  have hw := D.big
  have lo := D.low
  have hx : key none ∉ cell P i := by
    intro he
    have hn : realKeys (cell P i) = ∅ := by
      ext t
      simp only [real_member,notMem_empty,iff_false]
      intro ht
      have ht' := f (some t)
      rw [cell_eq ht,bare_real (v i) (bare_a (v i) ha) ht,if_pos he,
          fee,if_pos ha,if_pos hb,Test.rent] at ht'
      omega
    rw [if_pos he,hn,card_empty,Nat.cast_zero,zero_mul] at h
    have hm := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ D.k by omega)
      (show 0 ≤ D.W by omega)
    omega
  refine ⟨hx,?_⟩
  rw [if_neg hx] at h
  by_contra! hn
  have hm := mul_le_mul_of_nonneg_right
    (show ((realKeys (cell P i)).card : ℤ) + 1 ≤ D.k by omega) (show 0 ≤ D.W by omega)
  rw [add_mul,one_mul] at hm
  omega

#print axioms key_cap
#print axioms funded_gate
#print axioms large_gain
end Hed.PairGame
