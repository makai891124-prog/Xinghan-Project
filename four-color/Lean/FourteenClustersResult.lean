import FourteenClustersPair

/-! 三簇判据。只逐对检查交叠，不要求能同时翻动三者，也不预设总共有多少簇。 -/

namespace Xinghan.Joint.Clusters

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

open Xinghan.Joint.FanField
variable {σ τ ρ : V → V → V → Int} {g : V → Color}
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
open Xinghan.Joint.SignField
variable {o : Seat} {Q R S T : Seat → Int} {m n h : Int}
open Xinghan.Joint.RimSignal
variable {A B C : V → V → V → Prop}

theorem three (m : Completion.scene G s v Y fs)
    (f : balanced Y fs σ) (a : free Y fs σ A) (b : free Y fs σ B) (c : free Y fs σ C)
    (ab : silent fs σ (together A B)) (bc : silent fs σ (together B C))
    (ca : silent fs σ (together C A)) : DoubleUse G v := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,t⟩ := cannot_vanish m (a.balanced_after f)
  have u := (antipodes m bad f a b ab).2 i
  have w := (antipodes m bad f b c bc).2 i
  have y := (antipodes m bad f c a ca).2 i
  unfold rim charge at *
  omega

theorem disjoint_three (m : Completion.scene G s v Y fs)
    (f : balanced Y fs σ) (a : free Y fs σ A) (b : free Y fs σ B) (c : free Y fs σ C)
    (ab : separate fs A B) (bc : separate fs B C) (ca : separate fs C A) : DoubleUse G v :=
  three m f a b c (ab.silent σ) (bc.silent σ) (ca.silent σ)

theorem contact (m : Completion.scene G s v Y fs) (bad : ¬DoubleUse G v)
    (f : balanced Y fs σ) (a : free Y fs σ A) (b : free Y fs σ B)
    (t : ¬opposite (rim Y fs (flip σ A)) (rim Y fs (flip σ B))) :
    ∃ x, charge fs (part σ (together A B)) x ≠ 0 := by
  apply Classical.byContradiction
  intro no
  exact t (antipodes m bad f a b (fun x => Classical.byContradiction fun p => no ⟨x,p⟩)).2

end Xinghan.Joint.Clusters
