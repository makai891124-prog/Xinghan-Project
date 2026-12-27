import ThirteenCrossDelete

/-! 任何一条跨组边都没有只用这两色的替代路。允许任意长、有重复顶点的绕行。 -/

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

open Xinghan.Shadow.Ink
variable {I J M N : Graph V} {b₀ c₀ : Color}
def noBypass (G : Graph V) (d : V → Color) :=
  ∀ x y, G.edge x y → mask d x ≠ mask d y →
    ¬ Link (skip G x y).edge d (d x) (d y) x y

theorem two_lift {d₁ : V → Color} (x₀ : Two d₁ b₀ c₀ x) (y₀ : Two d₁ b₀ c₀ y)
    (p : Link G.edge d₁ (d₁ x) (d₁ y) a b) : Link G.edge d₁ b₀ c₀ a b := by
  have m (z) (w : Two d₁ (d₁ x) (d₁ y) z) : Two d₁ b₀ c₀ z := by
    unfold Two at *
    grind only
  induction p with
  | start u => exact .start (m _ u)
  | step _ e u ih => exact ih.step e (m _ u)

theorem replace_edge (other : Link (skip G x y).edge d₁ (d₁ x) (d₁ y) x y)
    (p : Link G.edge d₁ b₀ c₀ a b) : Link (skip G x y).edge d₁ b₀ c₀ a b := by
  induction p with
  | start t => exact .start t
  | @step i j w e k ih =>
    by_cases t : i = x ∧ j = y
    · obtain ⟨rfl,rfl⟩ := t
      exact ih.append (two_lift w.ends k other)
    by_cases f : i = y ∧ j = x
    · obtain ⟨rfl,rfl⟩ := f
      exact ih.append (reverse_walk (two_lift k w.ends other))
    exact ih.step (.inl ⟨undirect e,t,f⟩) k

theorem anchors.keep (a : anchors G s Y f d₁)
    (other : Link (skip G x y).edge d₁ (d₁ x) (d₁ y) x y) :
    anchors (skip G x y) s Y f d₁ := by
  have more (b c : Color) (t : List V) (m : rooted G (Two d₁ b c) s t) :
      rooted (skip G x y) (Two d₁ b c) s t := by
    intro i mi hit
    obtain ⟨j,mj,q⟩ := m i mi hit
    exact ⟨j,mj,replace_edge other q⟩
  exact ⟨more _ _ _ a.ab,more _ _ _ a.dc,more _ _ _ a.ac,more _ _ _ a.bd⟩

theorem exact_budget (wheel : Wheel G v Y) (fill : TriangleSpan (cut G v).edge)
    (sup : Supports (cut G v) s) (off : v ∉ s) (ok : Good G v d₁)
    (ch : Chart (d₁ ∘ Y) p f) (pair : (f .B).1 = (f .C).1)
    (a : anchors (cut G v) s Y f d₁) :
    mass (cut G v) (mask d₁) s + 10 = 4 * s.length ∧
    (∀ x y, (cut G v).edge x y → mask d₁ x ≠ mask d₁ y →
      ¬anchors (skip (cut G v) x y) s Y f d₁) ∧ noBypass (cut G v) d₁ := by
  have eq := Nat.le_antisymm (border_upper wheel fill sup off ch pair)
    (five_lower wheel sup sup ok ch pair a)
  have drop (x y) (e : (cut G v).edge x y) (d : mask d₁ x ≠ mask d₁ y) :
      ¬anchors (skip (cut G v) x y) s Y f d₁ := by
    intro r
    have su : Supports (skip (cut G v) x y) s := ⟨sup.1,fun _ _ p => sup.2 _ _ p.1⟩
    have l := five_lower wheel sup su (fun i j t => ok i j t.1) ch pair r
    have g := mass_drop sup e d
    omega
  exact ⟨eq,drop,fun x y e d p => drop x y e d (a.keep p)⟩

theorem off_center (wheel : Wheel G v Y) (links : boundaryLinks (cut G v) s Y d₁) :
    v ∉ s := by
  intro m
  have diff : (d₁ v).1 ≠ (!(d₁ v).1,false).1 := by simp
  obtain ⟨i,path⟩ := links _ _ diff v m (.inl rfl)
  have eq {a : V} (p : Link (cut G v).edge d₁ (d₁ v) (!(d₁ v).1,false) v a) : a = v := by
    induction p with
    | start => rfl
    | step _ e _ ih => exact ((undirect e).2.1 ih).elim
  exact (wheel.edge i).2.1 (eq path)

end Xinghan.Joint.Crossing
