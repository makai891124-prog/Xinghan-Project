import ThirteenFanArms

/-! 原来的五圈中心 v 只用于平面性检查。两条接到相反根的路在 v 接合。 -/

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


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {i₁ i₂ i₃ i₄ i₅ i₆ : V} {k₁ k₂ k₃ k₄ k₅ k₆ : V}
variable {y m n : V} {δ : Bits G v x l c}


theorem Panel.long_way (P : Panel G v x l f c) (root : RootPair x m n)
    (left : P.acWay σ n b) (right : P.acWay τ m a) (az : (cut G v).edge a z) :
    Walk G.edge (P.crossArm σ τ m n z) b z := by
  have mn : G.edge v m ∧ G.edge v n := by
    rcases root with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨P.wheel.spoke p,P.wheel.spoke s⟩
    exact ⟨P.wheel.spoke s,P.wheel.spoke p⟩
  let U := P.crossArm σ τ m n z
  have l : Walk (cut G v).edge U n b :=
    Fixed.stay_inside left fun _ p => .inr (.inr (.inl p))
  have r : Walk (cut G v).edge U m a :=
    Fixed.stay_inside right fun _ p => .inr (.inr (.inr p))
  have fromV : Walk G.edge U v a :=
    ((Walk.start (.inl rfl)).step (.inl mn.1) r.begins).append (road_in_graph r)
  exact (((Reduction.reverse_walk (road_in_graph l)).step (.inr mn.2)
    (.inl rfl)).append fromV).step (.inl az.1) (.inr (.inl rfl))

theorem Panel.before_u (P : Panel G v x l f c)
    (pair : P.onlyEdge σ τ u z) (hs : P.live σ) (ht : P.live τ)
    (root : RootPair x m n) (uv : u ≠ v) (hv : h ≠ v)
    (one : P.acWay σ m h) (two : P.acWay τ n h) (up : P.acWay τ n u) :
    ∃ i, Walk G.edge (P.elseArm σ τ m n u z) h i ∧
      (cut G v).edge i u ∧ P.start τ i = f A := by
  have walk : Link (cut G v).edge (P.start τ) (f A) (f C) h u :=
    (Reduction.reverse_walk two).append up
  have hu := (P.else_ac hs ht root pair hv one two).2
  obtain ⟨i,way,iu⟩ := (Reduction.stop_before walk hu hv).resolve_right
    (fun a => a.ends.2.1 rfl)
  have change : ∀ i, (Two (P.start τ) (f A) (f C) i ∧ i ≠ u ∧ i ≠ v) → i ≠ v :=
    fun _ w => w.2.2
  have l := keep_road (H := G) way change (fun _ _ _ _ e => e)
  have edge : (cut G v).edge i u := ⟨iu,way.ends.2.2,uv⟩
  · refine ⟨i,?_,edge,?_⟩
    · apply road_in_graph (v := v)
      refine Fixed.stay_inside l ?_
      intro a k
      have q : P.acWay σ h a := Fixed.stay_inside k fun _ t =>
        P.gain_at (P.only_reverse pair) t.ends.1 t.ends.2.1
      have r : P.acWay τ h a := Fixed.stay_inside k fun _ t => t.ends.1
      exact P.else_ac hs ht root pair k.ends.2.2 (Walk.append one q) (Walk.append two r)
    exact way.ends.1.resolve_right fun e =>
      (P.space_spec.mp (P.start_mem τ)).1.1 _ _ edge (e.trans pair.2.2.1.symm)

end Xinghan.Joint
