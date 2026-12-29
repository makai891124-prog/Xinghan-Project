import Pins

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

variable {D : Type} {G : Hypermap D} {b : D → Bool} {u : D → Digit}


lemma Pins.constant_on (hb : Pins G b) (x : D) (k : ℕ) :
    b (G.face^[k] x) = b x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',hb.face,ih]

lemma pinned_sum (hb : Pins G b) (u : D → Digit) {x : D} (hx : b x = true) (k : ℕ) :
    total G.face (reading G b u) x k =
      total G.face (fun y => u (G.node (G.node y))) x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [total,total,ih]
    simp only [reading,hb.constant_on,hx,ite_true]

variable [Fintype D]

lemma free_sum (hb : Pins G b) (hu : Flux G b u) (h : G.Plain)
    {x : D} (hx : b x = false) (k : ℕ) :
    total G.face (reading G b u) x k = u (G.face^[k] x) - u x := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,ih]
    unfold reading
    rw [hb.constant_on x,hx,ite_eq_right (by decide),iterate_succ_apply',G.plain_eq' h,hu.reverse]
    rw [← sub_eq_add_neg,add_comm,sub_add_sub_cancel]

/-- All unsolved equations lie on marked faces. -/
theorem pin_charge (hb : Pins G b) (hu : Flux G b u) (h : G.Plain) (x : D) :
    charge G.face (reading G b u) x = (if b x then balanceAt G u x else 0) := by
  cases hx : b x with
  | true => exact pinned_sum hb u hx _
  | false =>
    unfold charge
    rw [free_sum hb hu h hx,iter_order G.faceI,sub_self]
    rfl

theorem pins_signs (hb : Pins G b) (hu : Flux G b u) (h : G.PlainCubic) :
    Signs G (reading G b u) ↔ Balanced G b u := by
  constructor
  · intro hs x hx
    have hv := pin_charge hb hu h.plain x
    rw [hx,ite_eq_left rfl] at hv
    exact hv.symm.trans (hs.zero x)
  · intro hs
    refine ⟨hu.live hb h.cubic,hu.turns hb h.cubic,?_⟩
    intro x
    change charge _ _ _ = 0
    rw [pin_charge hb hu h.plain]
    split
    · exact hs _ (by assumption)
    · rfl

theorem colour_pins (hp : G.Planar) (h : G.PlainCubic) (hb : Pins G b) (hu : Flux G b u)
    (bal : Balanced G b u) : G.FourColorable :=
  (signs_iff hp h).mp ⟨_,(pins_signs hb hu h).mpr bal⟩

end Xinghan.Plane
