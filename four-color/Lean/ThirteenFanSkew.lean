import ThirteenFanAcross

/-! 在 u 前停下后，最后一个 A 点只能是公共点或第一个内部 A 点。 -/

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


theorem Panel.fixedSix.read_a (k : P.fixedSix u z y d a w b e)
    (edge : (cut G v).edge h u) (r : P.start τ h = f A) :
    h = y ∨ h = a ∨ h = b := by
  have h' := k.cover h edge (.inl ⟨τ,r⟩)
  have n {o : V} (v : P.constant_neighbor u o D) : h ≠ o := by
    intro eq
    subst o
    exact nomatch P.chart.separate (r.symm.trans (v.2 τ))
  simpa [n k.dD,n k.wD,n k.eD] using h'

theorem Panel.short_way (P : Panel G v x l f c)
    (pair : P.onlyEdge σ τ u z) (hs : P.live σ) (ht : P.live τ)
    (root : RootPair x m n) (k : P.fixedSix u z y d a w b e)
    (other : P.fixedSix z u y i₁ i₂ i₃ h e)
    (l : P.acWay σ m y) (r : P.acWay τ n y)
    (au : P.acWay σ m a) (bu : P.acWay σ n b) (hz : P.acWay τ n h) :
    Walk G.edge (P.elseArm σ τ m n u z) e w := by
  let T := P.elseArm σ τ m n u z
  have up : P.acWay τ n u := Walk.step r (.inl k.yA.1) (.inr pair.2.2.1)
  have l' := P.via_neighbor pair.2.1 other.yA other.bA l
  obtain ⟨i,way,iu,color⟩ := P.before_u pair hs ht root k.yA.1.2.2 other.bA.1.2.1 l' hz up
  have freeA : T a := P.else_ac hs ht root pair k.aA.1.2.1 au
    (P.via_neighbor pair.2.2.1 k.yA k.aA r)
  have tail : Walk G.edge T i a := by
    rcases k.read_a iu color with rfl|rfl|rfl
    · exact ((Walk.start way.ends).step (.inl k.rim.yd.1) (P.else_d pair k.dD)).step
        (.inl k.rim.da.1) freeA
    · exact Walk.start freeA
    exact (way.ends.1 (.inr (.inr (.inl bu)))).elim
  have fromE : Walk G.edge T e h :=
    (Walk.start (P.else_d pair k.eD)).step (.inr other.rim.be.1) way.begins
  exact ((fromE.append way).append tail).step (.inl k.rim.aw.1) (P.else_d pair k.wD)

theorem Panel.no_skew (P : Panel G v x l f c)
    (pair : P.onlyEdge σ τ u z) (hs : P.live σ) (ht : P.live τ)
    (root : RootPair x m n) (k : P.fixedSix u z y d a w b e)
    (other : P.fixedSix z u y i₁ i₂ i₃ h e)
    (l : P.acWay σ m y) (r : P.acWay τ n y)
    (au : P.acWay σ m a) (bu : P.acWay σ n b)
    (uz : (cut G v).edge u z) (az : P.acWay τ m i₂) (bz : P.acWay τ n h) : False := by
  have nd := k.rim.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have bz' : b ≠ z := by
    intro eq
    subst b
    exact nomatch P.chart.separate ((k.bA.2 σ).symm.trans pair.2.1)
  let T := P.elseArm σ τ m n u z
  have x' := P.else_ac hs ht root pair k.yA.1.2.1 l r
  have a' := P.else_ac hs ht root pair k.aA.1.2.1 au
    (P.via_neighbor pair.2.2.1 k.yA k.aA r)
  have back : Walk G.edge (fun o => T o ∧ o ≠ e) w y :=
    (((Walk.start ⟨P.else_d pair k.wD,nd.2.2.2.1.2⟩).step (.inr k.rim.aw.1)
      ⟨a',nd.2.2.1.2.2⟩).step (.inr k.rim.da.1) ⟨P.else_d pair k.dD,nd.2.1.2.2.2⟩).step
      (.inr k.rim.yd.1) ⟨x',nd.1.2.2.2.2⟩
  exact fan_cut P.wheel.planar (G.symm k.bA.1.1) (G.symm k.eD.1.1)
    uz.1 (G.symm k.wD.1.1) k.rim.be.1 k.rim.ez.1 (G.symm k.rim.wb.1)
    k.rim.zy.1 bz' (P.cross_support ht root pair k.yA r) (fun _ h => h.2)
    (fun _ u t => t.1 u) (P.long_way root bu az other.aA.1)
    (P.short_way pair hs ht root k other l r au bu bz) back

end Xinghan.Joint
