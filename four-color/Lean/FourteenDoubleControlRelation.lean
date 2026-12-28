import FourteenOriginDiskResult

/-! 一簇点决定允许的观察位置，反过来一簇位置决定还能保留的点。先不限制空间和时间序列的大小。 -/

namespace Xinghan.Joint.DoubleControl

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}

variable {X F I : Type} {K : F → X → Prop} {S T : X → Prop} {A B : F → Prop}

def permit (K : F → X → Prop) (S : X → Prop) (f : F) := ∀ x, S x → K f x
def kept (K : F → X → Prop) (A : F → Prop) (x : X) := ∀ f, A f → K f x

def recover (K : F → X → Prop) (S : X → Prop) := kept K (permit K S)
def expand (K : F → X → Prop) (A : F → Prop) := permit K (kept K A)

theorem reverse_order (h : ∀ x, S x → T x) (K : F → X → Prop) :
    ∀ f, permit K T f → permit K S f := fun _ a x b => a x (h x b)

theorem restrict (h : ∀ f, A f → B f) (K : F → X → Prop) :
    ∀ x, kept K B x → kept K A x := fun _ a f b => a f (h f b)

theorem dual : (∀ f, A f → permit K S f) ↔ ∀ x, S x → kept K A x :=
  ⟨fun h x a f b => h f b x a,fun h f a x b => h x b f a⟩

theorem covers (K : F → X → Prop) (S : X → Prop) :
    ∀ x, S x → recover K S x := fun x h _ a => a x h

theorem contains (K : F → X → Prop) (A : F → Prop) :
    ∀ f, A f → expand K A f := fun f h _ a => a f h

theorem permits_again (K : F → X → Prop) (S : X → Prop) :
    permit K (recover K S) = permit K S := by
  funext f
  exact propext ⟨reverse_order (covers K S) K f,fun e x a => a f e⟩

theorem kept_again (K : F → X → Prop) (A : F → Prop) :
    kept K (expand K A) = kept K A := by
  funext x
  exact propext ⟨restrict (contains K A) K x,fun e f a => a x e⟩

theorem closure (K : F → X → Prop) (S : X → Prop) :
    recover K (recover K S) = recover K S := congrArg (kept K) (permits_again K S)

theorem saturation (K : F → X → Prop) (A : F → Prop) :
    expand K (expand K A) = expand K A := congrArg (permit K) (kept_again K A)

theorem equivalent : permit K S = permit K T ↔ recover K S = recover K T :=
  ⟨fun h => congrArg (kept K) h,fun h =>
    (permits_again K S).symm.trans ((congrArg (permit K) h).trans (permits_again K T))⟩

theorem point_iff (e : recover K S = S) (t : recover K T = T) :
    permit K S = permit K T ↔ S = T :=
  ⟨fun h => e.symm.trans ((equivalent.mp h).trans t),fun h => congrArg _ h⟩

theorem frame_iff (e : expand K A = A) (t : expand K B = B) :
    kept K A = kept K B ↔ A = B :=
  ⟨fun h => e.symm.trans ((congrArg (permit K) h).trans t),fun h => congrArg _ h⟩

theorem inverse (e : recover K S = S) (t : expand K A = A) :
    permit K S = A ↔ kept K A = S := by
  constructor
  · intro j
    rw [← j]
    exact e
  intro j
  rw [← j]
  exact t

end Xinghan.Joint.DoubleControl
