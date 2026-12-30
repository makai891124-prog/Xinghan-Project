import RimProbeSeatMark

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

def separateMarks (M : V → Fin 5 → Prop) (a b : V) := ∀ i, M a i → ¬M b i

def meetsSlot (M : V → Fin 5 → Prop) (a : V) (i : Fin 5) :=
  M a i ∨ M a (i+1)

structure faceMarks (M : V → Fin 5 → Prop) (a b c : V) : Prop where
  ab : separateMarks M a b
  bc : separateMarks M b c
  ca : separateMarks M c a
  hit : ∀ i, meetsSlot M a i ∨ meetsSlot M b i ∨ meetsSlot M c i

lemma faceMarks.roll (f : faceMarks M a b c) : faceMarks M b c a :=
  ⟨f.bc,f.ca,f.ab,fun i => (f.hit i).elim (fun r => .inr (.inr r))
    (fun r => r.elim Or.inl (fun v => .inr (.inl v)))⟩

lemma separateMarks.swap (e : separateMarks M a b) : separateMarks M b a :=
  fun i u v => e i v u

lemma faceMarks.flip (f : faceMarks M a b c) : faceMarks M c b a :=
  ⟨f.bc.swap,f.ab.swap,f.ca.swap,fun i => (f.hit i).elim (fun r => .inr (.inr r))
    (fun r => r.elim (fun v => .inr (.inl v)) Or.inl)⟩

lemma meetsSlot.lit (e : meetsSlot M a i) : lit M a :=
  e.elim (fun r => ⟨_,r⟩) (fun r => ⟨_,r⟩)

lemma dark_miss (e : ¬lit M a) (i) : ¬meetsSlot M a i := fun d => e d.lit

lemma solo.miss (h : solo M a i) (l : j ≠ i) (r : j+1 ≠ i) : ¬meetsSlot M a j :=
  fun v => v.elim (fun y => l ((h _).mp y)) (fun y => r ((h _).mp y))

lemma forkAt.miss (h : forkAt M a i) : ¬meetsSlot M a (i+2) := by
  rw [meetsSlot,h,h]
  exact (by decide : ∀ i : Fin 5, ¬((i+2 = i-1 ∨ i+2 = i+1) ∨
    (i+2+1 = i-1 ∨ i+2+1 = i+1))) i

lemma faceMarks.two (f : faceMarks M a b c) (d : ¬lit M a)
    (r : spacedMarks M c) : lit M b := by
  by_contra n
  have h (i) := ((f.hit i).resolve_left (dark_miss d i)).resolve_left (dark_miss n i)
  obtain ⟨i,m|m⟩ := r.centre (h 0).lit
  · exact (m.miss ((by decide : ∀ i : Fin 5, i+1 ≠ i) i)
      ((by decide : ∀ i : Fin 5, i+1+1 ≠ i) i)) (h (i+1))
  exact m.miss (h _)

theorem faceMarks.no_run (f : faceMarks M a b c)
    (u : markedAt M a (i-1)) (v : markedAt M b i) (w : markedAt M c (i+1)) : False := by
  rcases v with v|v
  · have a₁ := u.resolve_right (fun d => f.ab _ (by simpa using d.right) v.here)
    have a₃ := w.resolve_right (fun d => f.bc _ v.here (by simpa using d.left))
    have t := (by decide : ∀ i : Fin 5,
      (i+2 ≠ i-1 ∧ i+2+1 ≠ i-1) ∧ (i+2 ≠ i ∧ i+2+1 ≠ i) ∧
      (i+2 ≠ i+1 ∧ i+2+1 ≠ i+1)) i
    exact (a₃.miss t.2.2.1 t.2.2.2) (((f.hit _).resolve_left
      (a₁.miss t.1.1 t.1.2)).resolve_left (v.miss t.2.1.1 t.2.1.2))
  have a₁ := u.resolve_left (fun d => f.ab _ d.here v.left)
  have a₃ := w.resolve_left (fun d => f.bc _ v.right d.here)
  exact f.ca i (by simpa using a₃.left) (by simpa using a₁.right)
end Frontier

end Xinghan.Plane
