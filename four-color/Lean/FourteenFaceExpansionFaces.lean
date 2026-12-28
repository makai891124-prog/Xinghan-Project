import FourteenFacePairResult

/-! 只对面的出现位置作容斥。一个局部因子就能判别三点可否区分，整张面表一次归纳。 -/

namespace Xinghan.Joint.FaceExpansion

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

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

open AdjacencySum (simple link)
variable {r : V → Bool} {f₀ g₀ : V → Int}

open IndependentFields (shift translate member)
open KernelThreads (tied)
open Probes (character)
open PairReading (read)
variable {t₀ : V → Bool} {χ : (V → Bool) → Int}

open Alternating (form realizes)
variable {f₁ : Face V} {D' : List (Edge V)}

open FacePair (flip)
open AdjacencySum (presents)
open TriangleMass (number)


theorem joined (E D : List (Edge V)) (p q : V → Bool) :
    proper (E ++ D) p q ↔ proper E p q ∧ proper D p q := by
  simp only [proper,List.mem_append,or_imp,forall_and]

noncomputable def summand (ts : List (Face V)) (p q : V → Bool) :=
  (-1 : Int) ^ ts.length * form (ts.flatMap sides) p q

theorem first (f : Face V) (ts : List (Face V)) (p q : V → Bool) :
    summand (f::ts) p q = -form (sides f) p q * summand ts p q := by
  rw [summand,List.length_cons,List.flatMap_cons,Alternating.append,summand,Int.pow_succ]
  grind only

theorem faces (fs : List (Face V)) (p q : V → Bool) :
    acc (parts fs) (fun ts => summand ts p q) =
      2 ^ fs.length * mark (proper (fs.flatMap sides) p q) := by
  induction fs with
  | nil => simp [parts,acc,summand,form,phase,total,mark,proper]
  | cons f fs ih =>
    obtain ⟨x,y,z⟩ := f
    rw [acc,parts,List.map_append,List.sum_append,List.map_map]
    simp only [Function.comp_def,first]
    rw [sum_scale]
    change acc _ _ + _ * acc _ _ = _
    rw [ih,List.length_cons,List.flatMap_cons,joined,Int.pow_succ]
    rw [← FacePair.three]
    rcases Alternating.sign (sides (x,y,z)) p q with t|t <;>
      simp [t,mark] <;> split <;> omega

theorem fixed (a : inside s (ts.flatMap sides)) (nd : s.Nodup) :
    acc (switchCube s) (fun p => acc (switchCube s) fun q => summand ts p q) =
        2 ^ s.length * ((-1 : Int) ^ ts.length * size s (ts.flatMap sides)) := by
  unfold summand size
  simp only [SignedSum.factor,Alternating.scalar a nd]
  ac_rfl

end Xinghan.Joint.FaceExpansion
