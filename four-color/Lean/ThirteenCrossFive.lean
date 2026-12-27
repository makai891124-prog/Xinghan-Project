import ThirteenCrossCenter

/-! 把轮心放在 BC 一侧，三条通向 AD 的辐条使删点图的跨组上界少一。 -/

namespace Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

open Xinghan.Shadow (Seat Ink next raw Chart)
open Xinghan.Shadow.Seat
open Xinghan.Fixed (Wheel Good)
open Xinghan.Kempe (Color Link Two)
open Xinghan.BitFiber (mask)
variable {Y : Seat → V} {f : Ink → Color} {d₁ d₂ : V → Color}

theorem five_upper (wheel : Wheel G v Y) (fill : TriangleSpan (cut G v).edge)
    (sup : Supports (cut G v) s) (off : v ∉ s)
    (p₀ : h (Y p) ≠ h v) (r₀ : h (Y r) ≠ h v) (t₀ : h (Y .t) ≠ h v) :
    mass (cut G v) h s + 10 ≤ 4 * s.length := by
  have ok := supp_center wheel sup off
  have hit (i : Seat) (ne : h (Y i) ≠ h v) :
      Y i ∈ neighbors (band G h).edge s v :=
    Euler.mem_neighbors.mpr ⟨(sup.2 _ _ (wheel.edge i)).1,wheel.spoke i,ne.symm⟩
  have three : 3 ≤ (neighbors (band G h).edge s v).length := by
    have t := wheel.rim.1
    simp at t
    have nd : [Y p,Y r,Y .t].Nodup := by simp; grind only
    apply nd.length_le_of_subset
    intro i m
    simp at m
    rcases m with h|h|h
    · exact h.symm ▸ hit p p₀
    · exact h.symm ▸ hit r r₀
    exact h.symm ▸ hit .t t₀
  have lo := Euler.neighbors_length (E := (band G h).edge) (s := s) v
  have u := cross_bound h wheel.planar (tr_center wheel (input fill))
    ok (by simp only [List.length_cons]; omega)
  unfold mass at u
  rw [degreeSum_cons,List.length_cons] at u
  have same : mass (cut G v) h s = degreeSum (band G h).edge s := by
    apply degreeSum_congr (G := band (cut G v) h) (H := band G h)
    intro i j hi hj
    exact ⟨fun k => ⟨k.1.1,k.2⟩,
      fun t => ⟨⟨t.1,fun e => off (e ▸ hi),fun e => off (e ▸ hj)⟩,t.2⟩⟩
  omega

theorem outside_pair (ch : Chart (d₁ ∘ Y) p f) (pair : (f .B).1 = (f .C).1)
    (i : Ink) (b : i ≠ .B) (c : i ≠ .C) : (f i).1 ≠ (f .B).1 := by
  intro k
  have e : f .B ≠ f .C := fun eq => nomatch ch.separate eq
  exact (Fixed.two_in_one_bit _ _ _ e pair k).elim
    (fun t => b (ch.separate t)) (fun t => c (ch.separate t))

theorem border_upper (wheel : Wheel G v Y) (fill : TriangleSpan (cut G v).edge)
    (sup : Supports (cut G v) s) (off : v ∉ s)
    (ch : Chart (d₁ ∘ Y) p f) (pair : (f .B).1 = (f .C).1) :
    mass (cut G v) (mask d₁) s + 10 ≤ 4 * s.length := by
  let h (u : V) := if u = v then (f .B).1 else (d₁ u).1
  have seat (i : Seat) (eq : d₁ (Y i) = f (raw i))
      (b : raw i ≠ .B) (c : raw i ≠ .C) : h (Y i) ≠ h v := by
    simp only [h,ite_eq_right (wheel.edge i).2.1,ite_eq_left,eq]
    exact outside_pair ch pair _ b c
  have g := five_upper wheel fill sup off (seat p (ch.read p) (by decide) (by decide))
    (seat r (ch.read r) (by decide) (by decide)) (seat .t (ch.read .t) (by decide) (by decide))
  have eq : mass (cut G v) h s = mass (cut G v) (mask d₁) s := by
    apply degreeSum_congr (G := band (cut G v) h) (H := band (cut G v) (mask d₁))
    intro i j hi hj
    have u : i ≠ v := fun k => off (k ▸ hi)
    have t : j ≠ v := fun k => off (k ▸ hj)
    simp only [band,mask,h,ite_eq_right u,ite_eq_right t]
  rwa [eq] at g

end Xinghan.Joint.Crossing
