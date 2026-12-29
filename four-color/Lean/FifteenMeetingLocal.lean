import FifteenMeetingQuestions

/-!
除了沿居中边归组，也可只在每张三角面内传递偏移边的变化。两种算法给出相同的可变表。
-/
namespace Xinghan.Marked.Meeting

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)
open MovingOrigin (Place Chart)

variable {S : Type} {G : Graph S} {p q f r : S → Bool} {fs : List (Face S)}
variable {v w : S → S → Bool} {i j k a b : S} {s : List S}

def Follows (G : Graph S) (fs : List (Face S)) (v w : S → S → Bool) :=
  (∀ i j, Middle G v i j → w i j=false) ∧ Symmetric G w ∧
  ∀ i j k, CyclicFace fs i j k → v i j=true → v j k=true → w i j=w j k

theorem spin {i j k : S} (l : CyclicFace fs i j k) : CyclicFace fs j k i :=
  l.elim (fun e => Or.inr (Or.inr e)) (fun t => t.elim Or.inl (fun e => Or.inr (Or.inl e)))

theorem agree_face (m : Centered fs v) (t : CyclicFace fs i j k) (x : v i j=true)
    (y : v j k=true) : v k i=false := by
  rcases m _ _ _ t with ⟨d,e,f⟩|⟨d,e,f⟩|⟨d,e,f⟩ <;> simp_all

theorem follow_even (r : Eliminate.validFaces G fs) (m : Centered fs v)
    (l : Follows G fs v w) : EvenFaces fs w := by
  intro x y z t
  obtain ⟨a,b,c⟩ := Gauge.tri_edges r t
  rcases m _ _ _ t with ⟨d,e,f⟩|⟨d,e,f⟩|⟨d,e,f⟩
  · simp [l.1 _ _ ⟨a,d⟩,l.2.2 _ _ _ (spin t) e f]
  · simp [l.1 _ _ ⟨b,e⟩,l.2.2 _ _ _ (spin (spin t)) f d]
  simp [l.1 _ _ ⟨c,f⟩,l.2.2 _ _ _ t d e]

theorem local_exact (r : Eliminate.validFaces G fs) (g : Gauge.exact_table G fs)
    (u : Symmetric G v) (m : Centered fs v) :
    Follows G fs v w ↔ Allowed G v w := by
  constructor
  · intro h
    obtain ⟨f,t⟩ := integrate g h.2.1 (follow_even r m h)
    exact (free r g u m).mpr ⟨f,fun i j e => (zero _ _).mp
      ((t _ _ e.1).trans (h.1 _ _ e)),t⟩
  intro h
  refine ⟨h.1,reversible u h,?_⟩
  intro i j k t x y
  obtain ⟨a,b,c⟩ := Gauge.tri_edges r t
  exact h.2 _ _ _ _ ⟨a,x⟩ ⟨b,y⟩ (.inr ⟨(blocks u ⟨c,agree_face m t x y⟩).symm,rfl⟩)

end Xinghan.Marked.Meeting
