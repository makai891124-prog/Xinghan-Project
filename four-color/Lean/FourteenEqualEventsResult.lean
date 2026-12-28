import FourteenEqualEventsPass

/-! 把选中的颜色逐点接回十时刻整数环绕。因此若没有三色分歧格，对半事件图中必有一条不重复节点的负闭路。 -/

namespace Xinghan.Joint.EqualEvents

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Fixed (Wheel pos)
open Xinghan.Shadow (atSeat next)
open Xinghan.Ten (Time Stamp outer recent Sparse Pair Triangle winding integer_lift)
open Xinghan.Flux (surface_iff)
open SquareTurn (compatible)
open Chambers (tri)
open TwinField (patch)
open TwinNumbers (beyond)
open OuterKernel (trace)
open RimPhase (state fringe phase roll tick track rooted)
open PhaseSteps (code wheel onward five_tick)
open SignedSum (acc mark change exchange marked)
open PhaseMass (mass)
open Xinghan.Fixed (switchCube cube_nodup)
variable {p q r t : V → Bool} {Z : Seat → V} {ρ τ : Seat → Bool}
  {i₁ i₂ : Seat} {i₀ j₀ : Time} {c₁ c₂ : Color} {N : Int}
  {A : Time → V → Color → Int} {f : Face V}

open PulseField (cA cB cC cD table quiet splitAt)
variable {B C : (V → Bool) → (V → Bool) → Prop} {X : Type} {s₀ : List X}
  {F H₀ : X → Int} {R : (V → Bool) → (V → Bool) → Int}

open PulseMass (count cell live)
open Xinghan.Fixed (turn)
open Xinghan.Shadow (back redo undo)

open TenSlices (frame signs grid interior)
open IndependentFields (member)
open PulseField (peaks)

variable {R₀ : X → X → Prop} {W₀ : X → X → Int}
  {H₁ : Time → V → Color → Prop} {g : Time → V → Color}
  {i₃ : Time}

variable {u₁ w₁ z₁ : Event V} {ψ : Event V → Int} {es : List (Edge (Event V))}

open Xinghan.Shadow (Ink)
def decode : Color → Ink
  | (false,false) => .A
  | (true,true) => .B
  | (false,true) => .C
  | (true,false) => .D

theorem injective : Function.Injective decode := by
  let back : Ink → Color := fun c => match c with
    | .A => cA | .B => cB | .C => cC | .D => cD
  have r (k : Color) : back (decode k) = k := by
    rcases k with ⟨x,y⟩
    cases x <;> cases y <;> rfl
  exact fun {x y} h => (r x).symm.trans ((congrArg back h).trans (r y))

theorem impossible (a : table G Y N A) (s : Surface G.edge Y fs) (b : evenField G A N ψ)
    (h : ∀ i x, choose A N ψ (spot i x (g i x))) : False := by
  let f : V → Time → Ink := fun x i => decode (g i x)
  have c (x) : Ten.Clock (f x) := by
    intro i
    have k (t : Color) (u : Color) : decode t = decode u ↔ t = u :=
      ⟨fun e => injective e,congrArg _⟩
    change (decode (g (i+1) x) = decode cB ↔ decode (g i x) = decode cD) ∧
      (decode (g (i+1) x) = decode cC ↔ decode (g i x) = decode cB)
    simp only [k]
    exact ⟨(time a b h _ _).1.symm,(time a b h _ _).2.symm⟩
  have step (x y) (e : G.edge x y) : Pair (Ten.stamp (f x)) (Ten.stamp (f y)) := by
    refine (c x).pair (c y) ?_
    intro i k
    have u : clash G (spot i x (g i x)) (spot i y (g i y)) :=
      ⟨rfl,.inr ⟨e,injective k⟩⟩
    exact forbid a b u (h i x) (h i y)
  have boundary (j : Seat) : Ten.stamp (f (Y j)) = outer j := by
    funext i
    apply propext
    rw [← rim a b h]
    change decode (g i (Y j)) = decode cD ↔ _
    exact ⟨fun e => injective e,congrArg _⟩
  exact integer_lift.impossible (surface_iff.mpr ⟨fs,s⟩) (fun x => Ten.stamp (f x)) boundary
    fun x y z u v w => ⟨(c x).sparse,(c y).sparse,(c z).sparse,step x y u,step y z v,step z x w⟩

def cycle (G : Graph V) (A : Time → V → Color → Int) (N : Int)
    (u : Event V) (es : List (Edge (Event V))) :=
  Travel (link G A N) u u es ∧ (es.map Prod.fst).Nodup ∧ ¬2 ∣ lineSum changeBit es

theorem required (a : table G Y N A) (s : Surface G.edge Y fs)
    (k : ∀ i x, ¬forked A N i x) : ∃ u es, cycle G A N u es := by
  refine Classical.byContradiction fun m => ?_
  have even (u es) (h : Travel (link G A N) u u es) : 2 ∣ lineSum changeBit es :=
    Classical.byContradiction fun z => m (h.odd_simple z)
  obtain ⟨ψ,b⟩ := parity symmetric even
  have e (i x) := some_choice b (k i x)
  exact impossible (g := fun i x => Classical.choose (e i x)) a s b
    fun i x => Classical.choose_spec (e i x)

end Xinghan.Joint.EqualEvents
