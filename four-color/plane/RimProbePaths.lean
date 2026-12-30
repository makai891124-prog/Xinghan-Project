import RimProbeNamed

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


lemma next0 {P : Hue → Prop} (p1 : P q1) (p2 : P q2) (p3 : P q3) :
    ∀ x, q0 ≠ x → P x := by
  intro x d
  rcases palette_exhaust x with rfl|rfl|rfl|rfl
  · exact (d rfl).elim
  · exact p1
  · exact p2
  · exact p3

lemma next1 {P : Hue → Prop} (p0 : P q0) (p2 : P q2) (p3 : P q3) :
    ∀ x, q1 ≠ x → P x := by
  intro x d
  rcases palette_exhaust x with rfl|rfl|rfl|rfl
  · exact p0
  · exact (d rfl).elim
  · exact p2
  · exact p3

lemma next2 {P : Hue → Prop} (p0 : P q0) (p1 : P q1) (p3 : P q3) :
    ∀ x, q2 ≠ x → P x := by
  intro x d
  rcases palette_exhaust x with rfl|rfl|rfl|rfl
  · exact p0
  · exact p1
  · exact (d rfl).elim
  · exact p3

lemma next3 {P : Hue → Prop} (p0 : P q0) (p1 : P q1) (p2 : P q2) :
    ∀ x, q3 ≠ x → P x := by
  intro x d
  rcases palette_exhaust x with rfl|rfl|rfl|rfl
  · exact p0
  · exact p1
  · exact p2
  · exact (d rfl).elim

lemma last0 {P : Hue → Prop} (p1 : P q1) (p2 : P q2) (p3 : P q3) :
    ∀ x, q0 ≠ x → x ≠ q0 → P x := by
  intro x d f
  rcases palette_exhaust x with rfl|rfl|rfl|rfl
  · exact (d rfl).elim
  · exact p1
  · exact p2
  · exact p3

lemma last1 {P : Hue → Prop} (p2 : P q2) (p3 : P q3) :
    ∀ x, q1 ≠ x → x ≠ q0 → P x := by
  intro x d f
  rcases palette_exhaust x with rfl|rfl|rfl|rfl
  · exact (f rfl).elim
  · exact (d rfl).elim
  · exact p2
  · exact p3

lemma last2 {P : Hue → Prop} (p1 : P q1) (p3 : P q3) :
    ∀ x, q2 ≠ x → x ≠ q0 → P x := by
  intro x d f
  rcases palette_exhaust x with rfl|rfl|rfl|rfl
  · exact (f rfl).elim
  · exact p1
  · exact (d rfl).elim
  · exact p3

lemma last3 {P : Hue → Prop} (p1 : P q1) (p2 : P q2) :
    ∀ x, q3 ≠ x → x ≠ q0 → P x := by
  intro x d f
  rcases palette_exhaust x with rfl|rfl|rfl|rfl
  · exact (f rfl).elim
  · exact p1
  · exact p2
  · exact (d rfl).elim

def Suffix (P : Six → Prop) : Prop :=
  (∀ b, q2 ≠ b → ∀ c, b ≠ c → ∀ d, c ≠ d → d ≠ q0 → P (six q0 q1 q2 b c d)) ∧
  (∀ c, q2 ≠ c → ∀ d, c ≠ d → d ≠ q0 → P (six q0 q1 q0 q2 c d)) ∧
  (∀ d, q2 ≠ d → d ≠ q0 → P (six q0 q1 q0 q1 q2 d)) ∧
  P (six q0 q1 q0 q1 q0 q2) ∧ P (six q0 q1 q0 q1 q0 q1)

theorem suffix_of_named {P : Six → Prop} (a : Named P) : Suffix P := by
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30⟩ := a
  exact ⟨(next2 (next0 (last1 r11 r12) (last2 r13 r14) (last3 r15 r16)) (next1 (last0 r17 r18 r19) (last2 r20 r21) (last3 r22 r23)) (next3 (last0 r24 r25 r26) (last1 r27 r28) (last2 r29 r30))),
    (next2 (last0 r4 r5 r6) (last1 r7 r8) (last3 r9 r10)),
    (last2 r2 r3),
    r1,
    r0⟩

end Frontier

end Xinghan.Plane
