import ThirteenAntipodes

/-!
# 同一分量的任意走法必须跨越五个切口

不要求走法简单。每个切口在列表中按重数净正穿越一次。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface Integrates)
open Xinghan.Ten (stamp Time Edge)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}


open Xinghan.Ten (Face)

open Xinghan.Reduction (reverse_walk)

def Setup.withinBC (P : Setup G v x l f c) (i : K G v x l c) (a b : V) :=
  P.owner a = some i ∧ P.owner b = some i ∧ (cut G v).edge a b

theorem Setup.within_travel (P : Setup G v x l f c)
    (my : P.owner y = some i) (mz : P.owner z = some i) :
    canTravel (P.withinBC i) y z := by
  have v₁ := (tag_mem_iff i y).mp (P.owner_tag my).2
  have v₂ := (tag_mem_iff i z).mp (P.owner_tag mz).2
  obtain ⟨o,_,h⟩ := i.property
  rw [h] at v₁ v₂
  have way := (reverse_walk v₁).append v₂
  clear v₂ mz
  induction way with
  | start => exact ⟨[],.here _⟩
  | @step a b path e _ ih =>
    have ab : (cut G v).edge a b := e.elim (fun k => k.1) (fun k => (cut G v).symm k.1)
    have owner {u} (p : Reach (cut G v).edge c y u) : P.owner u = some i := by
      unfold Setup.owner
      rw [← mask_along p,← tag_eq (Fixed.lanePin x l) p]
      exact my
    obtain ⟨L,t⟩ := ih
    have ed : P.withinBC i a b := ⟨owner path,owner (path.step e trivial),ab⟩
    exact ⟨_,t.join (.next ed (.here b))⟩

variable {R : V → V → Prop} {es : List (Edge V)}

theorem Travel.distance (walk : Travel R a b es) (F : V → Int)
    (step : ∀ u v, R u v → (F u - F v).natAbs ≤ 1) :
    (F a - F b).natAbs ≤ es.length := by
  induction walk with
  | here => simp
  | @next a b d es e _ ih =>
    have h := step a b e
    rw [List.length_cons]
    omega

noncomputable def levelFlux (F : V → Int) (k : Int) (a b : V) : Int :=
  unitOf (F a = k ∧ F b = k+1) - unitOf (F b = k ∧ F a = k+1)

theorem Travel.crossing_sum (walk : Travel R a b es) (F : V → Int) (k : Int)
    (step : ∀ u v, R u v → (F u - F v).natAbs ≤ 1) (l : F a ≤ k) (r : k < F b) :
    lineSum (levelFlux F k) es = 1 := by
  let ψ (u : V) := unitOf (k < F u)
  have h : lineSum (levelFlux F k) es = ψ b - ψ a := by
    apply walk.telescopes
    intro u z t
    have := step u z t
    unfold levelFlux ψ unitOf
    split <;> split <;> split <;> split <;> omega
  simpa [ψ,unitOf,r,Int.not_lt.mpr l] using h

theorem Travel.crossing_edge (walk : Travel R a b es) (F : V → Int) (k : Int)
    (step : ∀ u v, R u v → (F u - F v).natAbs ≤ 1) (l : F a ≤ k) (r : k < F b) :
    ∃ u v, (u,v) ∈ es ∧ R u v ∧ F u = k ∧ F v = k + 1 := by
  induction walk with
  | here => omega
  | @next a b d es e _ ih =>
    by_cases h : F b ≤ k
    · obtain ⟨u,v,m,p,q⟩ := ih h r
      exact ⟨u,v,List.mem_cons_of_mem _ m,p,q⟩
    have t := step a b e
    exact ⟨a,b,List.mem_cons_self,e,by omega,by omega⟩

theorem Setup.five_levels (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (walk : Travel (P.withinBC i) y z es)
    (a : P.bandAt σ τ y = 0) (b : P.bandAt σ τ z = 5) :
    5 ≤ es.length ∧ ∀ k : Int, 0 ≤ k → k < 5 →
      lineSum (levelFlux (P.bandAt σ τ) k) es = 1 ∧
      ∃ u w, (u,w) ∈ es ∧ P.withinBC i u w ∧ P.bandAt σ τ u = k ∧
        P.bandAt σ τ w = k + 1 := by
  have step := fun u w (h : P.withinBC i u w) => P.band_step hs ht go go' diff h.1 h.2.1 h.2.2
  have d := walk.distance _ step
  exact ⟨by omega,fun k l r => ⟨walk.crossing_sum _ k step (by omega) (by omega),
    walk.crossing_edge _ k step (by omega) (by omega)⟩⟩

end Xinghan.Joint
