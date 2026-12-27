import ThirteenOuterRest

/-!
# 把第三点保留在对边表中

表项为 (y,a,b)，y 是目标分量内的点，a→b 是所在面上的有向对边。
消去第一列恰好回到原表，顺序和重数都保留。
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


open Xinghan.Ten (Face sides border)

noncomputable def Setup.tipAt (P : Setup G v x l f c) (i : K G v x l c)
    (y a b : V) : List (Face V) :=
  (P.oppositeAt i y a b).map (fun e => (y,e))

noncomputable def Setup.tips (P : Setup G v x l f c) (i : K G v x l c)
    (r : Face V) :=
  P.tipAt i r.1 r.2.1 r.2.2 ++ P.tipAt i r.2.1 r.2.2 r.1 ++ P.tipAt i r.2.2 r.1 r.2.1

theorem Setup.forget_tip (P : Setup G v x l f c) (i : K G v x l c)
    (fs : List (Face V)) :
    (fs.flatMap (P.tips i)).map Prod.snd = fs.flatMap (P.collarAt i) := by
  induction fs with
  | nil => rfl
  | cons t fs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,ih]
    simp [Setup.tips,Setup.tipAt,Setup.collarAt,Function.comp_def]

theorem Setup.tip_spec (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (mem : (y,a,b) ∈ fs.flatMap (P.tips i)) :
    CyclicFace fs y a b ∧ P.owner y = some i ∧
      (cut G v).edge y a ∧ (cut G v).edge b y ∧ P.collar i a b := by
  obtain ⟨⟨d,e,u⟩,m,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨de,eu,ud⟩ := surface.1 _ m
  have part {r t z} (mem : (y,a,b) ∈ P.tipAt i r t z)
      (f : CyclicFace fs r t z) (rt : (cut G v).edge r t)
      (tz : (cut G v).edge t z) (zr : (cut G v).edge z r) :
      CyclicFace fs y a b ∧ P.owner y = some i ∧
        (cut G v).edge y a ∧ (cut G v).edge b y ∧ P.collar i a b := by
    unfold Setup.tipAt Setup.oppositeAt at mem
    split at mem
    next k =>
      have eq := List.mem_singleton.mp mem
      cases eq
      exact ⟨f,k.1,rt,zr,P.owner_across rt tz zr k.1 k.2.1 k.2.2⟩
    next => contradiction
  simp only [Setup.tips,List.mem_append] at h
  rcases h with (h|h)|h
  · exact part h (.inl m) de eu ud
  · exact part h (.inr (.inr m)) eu ud de
  · exact part h (.inr (.inl m)) ud de eu

def tipSum (W : V → V → V → Int) (L : List (Face V)) : Int :=
  (L.map fun t => W t.1 t.2.1 t.2.2).sum

theorem tip_join (W : V → V → V → Int) (L T : List (Face V)) :
    tipSum W (L ++ T) = tipSum W L + tipSum W T := by simp [tipSum]

theorem Setup.tip_forget_sum (P : Setup G v x l f c) (i : K G v x l c)
    (fs : List (Face V)) (W : V → V → Int) :
    tipSum (fun _ a b => W a b) (fs.flatMap (P.tips i)) =
      lineSum W (fs.flatMap (P.collarAt i)) := by
  rw [← P.forget_tip i fs]
  simp [tipSum,lineSum,Function.comp_def]

end Xinghan.Joint
