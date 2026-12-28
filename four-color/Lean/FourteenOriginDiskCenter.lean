import FourteenOriginTurnIntegral

/-! 把中心接回圆盘。五个扇形上的局部闭合给出同一个中心值。 -/

namespace Xinghan.Joint.OriginDisk

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open MovingOrigin (Point Place Chart origin shift rotate view frame quadrant
  report upper lower mate cw ccw across pair choose)
variable {p q o r b : Point} {d k : Int} {c : Chart} {j : Place}

open Xinghan.Boundary (Proper Colorable)
variable {f g : V → Color} {s l : List V}

open OriginAtlas (Space joined aligned coherent cluster)

open OriginWalk (Positions Trace returns paired base sources start carries)
variable {P : Positions G}

open OriginTurn (Sum flat edge charge)
open Xinghan.Ten (Face)
open Xinghan.Shadow (Seat)
variable {Y : Seat → V} {fs : List (Face V)} {H : V → V → Int} {b₀ : V → Int}

def sections (v : V) (Y : Seat → V) (H : V → V → Int) :=
  ∀ i, 4 ∣ H v (Y i) + H (Y i) (Y (Shadow.next i)) + H (Y (Shadow.next i)) v

def matches_on (G : Graph V) (H : V → V → Int) (b : V → Int) :=
  ∀ x y, G.edge x y → 4 ∣ H x y - (b y - b x)

theorem rim_edge (m : Fixed.Wheel G v Y) (i : Seat) :
    (cut G v).edge (Y i) (Y (Shadow.next i)) := by
  refine ⟨m.ring i,?_,?_⟩
  · intro a
    have h := m.spoke i
    rw [a] at h
    exact G.irr _ h
  intro a
  have h := m.spoke (Shadow.next i)
  rw [a] at h
  exact G.irr _ h

theorem constant (m : Fixed.Wheel G v Y) (a : Gauge.skew G 4 H)
    (k : matches_on (cut G v) H b₀) (t : sections v Y H) (i : Seat) :
    (b₀ (Y i) - H v (Y i)) % 4 = (b₀ (Y .p) - H v (Y .p)) % 4 := by
  apply Heights.on_steps (Y := Y) (H₁ := fun x => (b₀ x - H v x) % 4)
  intro j
  have d := a _ _ (m.spoke (Shadow.next j))
  have e := k _ _ (rim_edge m j)
  have u := t j
  omega

theorem spoke (m : Fixed.Wheel G v Y) (a : Gauge.skew G 4 H)
    (k : matches_on (cut G v) H b₀) (t : sections v Y H) (e : G.edge v x) :
    4 ∣ H v x - (b₀ x - (b₀ (Y .p) - H v (Y .p))) := by
  have r := (m.rim.2 x).mpr e
  have h (j : Seat) : 4 ∣ H v (Y j) - (b₀ (Y j) - (b₀ (Y .p) - H v (Y .p))) := by
    have u := constant m a k t j
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with rfl|rfl|rfl|rfl|rfl
  · exact h .p
  · exact h .q
  · exact h .r
  · exact h .s
  exact h .t

theorem extend (m : Fixed.Wheel G v Y) (a : Gauge.skew G 4 H)
    (k : Gauge.primitive (cut G v) 4 H) (t : sections v Y H) :
    Gauge.primitive G 4 H := by
  obtain ⟨b,z⟩ := k
  let p := fun x => if x = v then b (Y .p) - H v (Y .p) else b x
  refine ⟨p,?_⟩
  intro x y e
  by_cases j : x = v
  · subst x
    have u : y ≠ v := fun h => G.irr v (h ▸ e)
    simpa only [p,ite_eq_left (Eq.refl v),ite_eq_right u] using spoke m a z t e
  by_cases u : y = v
  · subst y
    have r := spoke m a z t (G.symm e)
    have o := a _ _ e
    simp only [p,ite_eq_left (Eq.refl v),ite_eq_right j]
    omega
  simpa only [p,ite_eq_right j,ite_eq_right u] using z x y ⟨e,j,u⟩

end Xinghan.Joint.OriginDisk
