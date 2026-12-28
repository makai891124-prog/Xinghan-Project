import FourteenFanFieldExcept

/-! 顶点周围局部积分的充要条件。内点只须总量被模数整除，外点无须另加总量条件。 -/

namespace Xinghan.Joint.FanField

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

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
variable {p q : V → Int}


def internal (Y : Seat → V) (x : V) := ∀ o, Y o ≠ x

def integrates (D : List (Edge V)) (k : Int) (W : V → V → Int) :=
  ∃ p, ∀ a b, (a,b) ∈ D → k ∣ (W a b - gradient p a b)

theorem boundary (m : Completion.scene G s v Y fs) (o : Seat) (k : Int) (W : V → V → Int) :
    integrates (linkTable fs (Y o)) k W := by
  obtain ⟨p,h⟩ := potential_except m (m.wheel.edge o) (by
    intro p t
    rw [outside_sum m.shortest.1 m.wheel]
    have := t (Y (back o))
    omega) W
  refine ⟨p,?_⟩
  intro i j f
  rw [h i j f (by rintro rfl; exact no_in m o i f),Int.sub_self]
  exact Int.dvd_zero _

theorem loop (m : Completion.scene G s v Y fs) (n : internal Y x)
    (h : k ∣ total (linkTable fs x) W) : integrates (linkTable fs x) k W := by
  by_cases u : ∃ a, (cut G v).edge x a
  · obtain ⟨r,e⟩ := u
    obtain ⟨p,t⟩ := potential_except m e (by
      intro p _
      rw [inside_sum m.shortest.1 n]
      exact Int.le_refl 0) W
    refine ⟨p,?_⟩
    intro a b f
    by_cases z : b = r
    · subst b
      let R := fun i j => W i j - gradient p i j
      have g : total (linkTable fs x) R = W a r - gradient p a r := by
        apply focus (Core.link_nodup m.wheel m.shortest x) f
        intro i j d ne
        have k : j ≠ r := by
          rintro rfl
          have := single_at m x _ _ _ d f
          exact ne (by rw [this])
        unfold R
        rw [t i j d k,Int.sub_self]
      rw [← g,total_sub,inside_sum m.shortest.1 n,Int.sub_zero]
      exact h
    rw [t a b f z,Int.sub_self]
    exact Int.dvd_zero _
  refine ⟨fun _ => 0,?_⟩
  intro i j f
  exact False.elim (u ⟨i,(tri_edges m.shortest.1.1 (mem_table.mp f)).1⟩)

theorem criterion (m : Completion.scene G s v Y fs) (x : V) (k : Int) (W : V → V → Int) :
    integrates (linkTable fs x) k W ↔ (internal Y x → k ∣ total (linkTable fs x) W) := by
  constructor
  · rintro ⟨p,t⟩ h
    have g := total_dvd (W := fun i j => W i j - gradient p i j) t
    rwa [total_sub,inside_sum m.shortest.1 h,Int.sub_zero] at g
  intro t
  by_cases u : ∃ o, Y o = x
  · obtain ⟨o,rfl⟩ := u
    exact boundary m o k W
  have n : internal Y x := fun o h => u ⟨o,h⟩
  exact loop m n (t n)

end Xinghan.Joint.FanField
