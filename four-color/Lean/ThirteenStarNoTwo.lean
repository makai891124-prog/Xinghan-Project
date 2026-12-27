import ThirteenStarThird

/-! 排除同一顶点只收两次入口。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


variable (t : StarRun P Q R j p₀ q₀)

theorem Panel.unpinned_in (P : Panel G v x l f c)
    (surf : Surface (cut G v).edge x fs)
    (tagged : P.onBit j z) (m : (u,z) ∈ fs.flatMap sides) :
    (z,u) ∈ fs.flatMap sides := by
  have off (a : Seat) : z ≠ x a := by
    intro eq
    rw [eq] at tagged
    unfold onBit at tagged
    rw [tag_pin _ _ (show lanePin x l _ from .inr ⟨a,rfl⟩)] at tagged
    cases tagged
  have outer : (u,z) ∉ border x := by
    simp [border,off]
  obtain ⟨_,ins,p⟩ := surf
  rw [p.mem_iff] at m ⊢
  simp only [List.mem_append,List.mem_map,outer,false_or] at m ⊢
  rcases m with h|⟨⟨i,k⟩,h,eq⟩
  · exact .inr ⟨(u,z),h,rfl⟩
  cases eq
  exact .inl (.inr h)

theorem two_values {L : List α} {u z w : α} (n : L.length = 2)
    (a : u ∈ L) (b : z ∈ L) (ne : u ≠ z) (c : w ∈ L) : w = u ∨ w = z := by
  cases L with
  | nil => simp at a
  | cons e l =>
    cases l with
    | nil => simp at n
    | cons d s =>
      have h : s = [] := by simpa using n
      subst s
      simp only [List.mem_cons,List.not_mem_nil,or_false] at a b c
      grind only

theorem StarRun.distinct_ad (p : (t.front a).now.la)
    (q : (t.front d).now.ld) : a ≠ d := by
  intro e
  exact p.2.1 (e.symm ▸ q.1)

theorem StarRun.no_two (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.blue u) (m : CyclicFace fs u b e) :
    P.degreeAD fs u ≠ 2 := by
  intro n
  have exc := ((t.small_or_six surf len p m).resolve_left (by omega)).2.2
  obtain ⟨z,a,l,g,h,_,uniq⟩ := t.special surf len p exc
  obtain ⟨d,r⟩ := P.across surf p.1 l
  have fa := t.gap_a surf len p g.1 h l
  have fd := t.gap_d surf len p g.1 h r
  have ad := t.distinct_ad fa fd
  have ma := P.gap_outer surf t.out p.1 g.1 l
  have md := P.gap_outer surf t.out g.1 p.1 (cyclic_next (cyclic_next r))
  have ia : (a,u) ∈ P.entries fs u := List.mem_filter.mpr
    ⟨cyclic_side l,decide_eq_true (show P.into u _ from ⟨rfl,ma⟩)⟩
  have id' : (d,u) ∈ P.entries fs u := List.mem_filter.mpr
    ⟨P.unpinned_side surf p.1 (cyclic_side (cyclic_next r)),
     decide_eq_true (show P.into u _ from ⟨rfl,md⟩)⟩
  obtain ⟨k,step⟩ := face_of_side (P.unpinned_in surf p.1 (cyclic_side l))
  have ac : CyclicFace fs u a k := cyclic_next (cyclic_next step)
  obtain ⟨ua,ak,ku⟩ := edges_of_cyclic surf ac
  have outer : (P.frame k).ad := by
    rcases P.adjacent_row t.out p.1 ((cut G v).symm ku) with on|⟨ok,_⟩
    · have eq := uniq _ _ _ (cyclic_next (cyclic_next ac))
        (t.blue_step p on ((cut G v).symm ku))
      subst k
      exact (fa.2.1 (t.gap_d surf len p g.1 h ac).1).elim
    exact ok
  have ik : (k,u) ∈ P.entries fs u := List.mem_filter.mpr
    ⟨cyclic_side ac,decide_eq_true (show P.into u _ from ⟨rfl,outer⟩)⟩
  have ne : (a,u) ≠ (d,u) := fun eq => ad (congrArg Prod.fst eq)
  have eq := two_values n ia id' ne ik
  have dk : k = d := by
    rcases eq with ev|ev
    · have ka : k = a := congrArg Prod.fst ev
      exact ((cut G v).irr _ (ka ▸ ak)).elim
    exact congrArg Prod.fst ev
  subst k
  have H := t.aligned surf len ac (.inl p.1)
  have C := ViewPair.aligned_rot H
  obtain ⟨val,_,root⟩ := ViewPair.aligned_full H p.2 (t.outer_now md)
  have za := (edges_of_cyclic surf l).2.1
  have dz := (edges_of_cyclic surf r).2.1
  exact ViewPair.third_edge C.2.1 fa fd p.2 root
    ((ViewPair.six_rotate _ _ _).symm.trans val) h
    (Q.frame_link ((cut G v).symm ua)) (Q.frame_link ((cut G v).symm za))
    (Q.frame_link ku) (Q.frame_link dz) (Q.frame_good _)
    (Q.frame_mixed ak dz za)

end Xinghan.Joint
