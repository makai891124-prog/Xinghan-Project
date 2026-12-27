import ThirteenStarBudget
import SharedLink

/-! 一个出现在面表中的本位顶点，一定有一个由 AD 点进入的面角。 -/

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


theorem Panel.unpinned_side (P : Panel G v x l f c)
    (surf : Surface (cut G v).edge x fs)
    (tagged : P.onBit j u) (m : (u,z) ∈ fs.flatMap sides) :
    (z,u) ∈ fs.flatMap sides := by
  have off (a : Seat) : u ≠ x a := by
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

theorem face_of_side {u z : V} (m : (z,u) ∈ fs.flatMap sides) :
    ∃ w, CyclicFace fs u w z := by
  obtain ⟨⟨a,b,d⟩,y,m⟩ := List.mem_flatMap.mp m
  simp only [sides,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨d,.inr (.inr y)⟩
  · exact ⟨a,.inr (.inl y)⟩
  · exact ⟨b,.inl y⟩

theorem edges_of_cyclic (surf : Surface (cut G v).edge x fs) (m : CyclicFace fs u z w) :
    (cut G v).edge u z ∧ (cut G v).edge z w ∧ (cut G v).edge w u := by
  rcases m with k|k|k
  · exact surf.1 _ k
  · obtain ⟨a,b,d⟩ := surf.1 _ k
    exact ⟨d,a,b⟩
  obtain ⟨a,b,d⟩ := surf.1 _ k
  exact ⟨b,d,a⟩

theorem Panel.before_ad (P : Panel G v x l f c)
    (surf : Surface (cut G v).edge x fs) (out : P.outBC j)
    (on : P.onBit j u) (m : CyclicFace fs u z w) :
    ∃ a b, CyclicFace fs u a b ∧ (P.frame b).ad := by
  obtain ⟨ab,bd,da⟩ := edges_of_cyclic surf m
  have mm := (P.frame_mixed ab bd da).1
  rcases mm with um|zm|wm
  · exact ((P.frame_good _).mp um (out _ on).1).elim
  · have occ : (u,z) ∈ fs.flatMap sides := by
      apply List.mem_flatMap.mpr
      rcases m with h|h|h
      · exact ⟨_,h,by simp [sides]⟩
      · exact ⟨_,h,by simp [sides]⟩
      exact ⟨_,h,by simp [sides]⟩
    obtain ⟨a,k⟩ := face_of_side (P.unpinned_side surf on occ)
    exact ⟨a,z,k,zm⟩
  exact ⟨z,w,m,wm⟩

variable (t : StarRun P Q R j p₀ q₀)

theorem StarRun.rotate : t.score (a,b,d) = t.score (b,d,a) := by
  simp only [score,mark,Panel.sixFace]
  omega

theorem StarRun.full_cyclic (sat : t.saturated fs) (m : CyclicFace fs a b d)
    (hit : P.touches j (a,b,d)) : t.score (a,b,d) = 2 := by
  rcases m with k|k|k
  · exact sat _ (List.mem_filter.mpr ⟨k,decide_eq_true hit⟩)
  · rw [t.rotate]
    exact sat _ (List.mem_filter.mpr ⟨k,decide_eq_true (by unfold Panel.touches at *; grind only)⟩)
  rw [← t.rotate (d := b) (a := d) (b := a)]
  exact sat _ (List.mem_filter.mpr ⟨k,decide_eq_true (by unfold Panel.touches at *; grind only)⟩)

end Xinghan.Joint
