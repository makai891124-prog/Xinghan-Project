import FourteenBoundaryOriginResult

/-! 同时保留两次观测是否有一个共同见证点。把两次边缘选择视为一个有序对。 -/

namespace Xinghan.Joint.JointHit

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
variable {X F I : Type} {K : F → X → Prop} {S T : X → Prop} {A B : F × F → Prop}
  {p q : X} {f g : F} {φ : I → F}

def single (K : F → X → Prop) (S : X → Prop) (f : F) := ∃ p, S p ∧ K f p

def hits (K : F → X → Prop) (S : X → Prop) (z : F × F) :=
  ∃ p, S p ∧ K z.1 p ∧ K z.2 p

def leaves (K : F → X → Prop) (A : F × F → Prop) (p : X) :=
  ∀ f g, K f p → K g p → A (f,g)

def pins (K : F → X → Prop) (p : X) (f g : F) :=
  K f p ∧ K g p ∧ ∀ q, K f q → K g q → q = p

def separates (K : F → X → Prop) := ∀ p, ∃ f g, pins K p f g

theorem dual : (∀ z, hits K S z → A z) ↔ ∀ p, S p → leaves K A p := by
  constructor
  · exact fun h p t f g u w => h (f,g) ⟨p,t,u,w⟩
  rintro h ⟨f,g⟩ ⟨p,t,u,w⟩
  exact h p t f g u w

theorem less (h : ∀ p, S p → T p) : ∀ z, hits K S z → hits K T z := by
  rintro z ⟨p,t,u,w⟩
  exact ⟨p,h p t,u,w⟩

theorem basic (K : F → X → Prop) (S : X → Prop) :
    ∀ p, S p → leaves K (hits K S) p :=
  dual.mp (fun _ e => e)

theorem swap : hits K S (f,g) ↔ hits K S (g,f) := by
  constructor <;> rintro ⟨p,t,u,w⟩ <;> exact ⟨p,t,w,u⟩

theorem diagonal : hits K S (f,f) ↔ single K S f := by
  constructor
  · rintro ⟨p,t,u,_⟩
    exact ⟨p,t,u⟩
  rintro ⟨p,t,u⟩
  exact ⟨p,t,u,u⟩

theorem stable (K : F → X → Prop) (S : X → Prop) :
    hits K (leaves K (hits K S)) = hits K S := by
  funext z
  exact propext ⟨dual.mpr (fun _ t => t) z,less (basic K S) z⟩

theorem closed (K : F → X → Prop) (A : F × F → Prop) :
    leaves K (hits K (leaves K A)) = leaves K A := by
  funext p
  exact propext ⟨fun h f g u v => dual.mpr (fun _ t => t) (f,g) (h _ _ u v),basic _ _ p⟩

theorem read (h : pins K p f g) : hits K S (f,g) ↔ S p := by
  constructor
  · rintro ⟨q,t,u,w⟩
    rwa [← h.2.2 q u w]
  exact fun t => ⟨p,t,h.1,h.2.1⟩

theorem inverse (b : separates K) (S : X → Prop) : leaves K (hits K S) = S := by
  funext p
  obtain ⟨f,g,h⟩ := b p
  exact propext ⟨fun t => (read h).mp (t f g h.1 h.2.1),basic _ _ p⟩

end Xinghan.Joint.JointHit
