import FourteenTopLayerRim

/-! 每一张可删除的面都有一份区分其内点的全表核向量。删后核不会增大，而且必失去一份原读数。 -/

namespace Xinghan.Joint.TopLayer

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

open TriangleRatio (free)
open FaceExpansion (weight signed partition)
variable {f₂ : Face V}

open IndependentFields (completions)
open FiveMoment (level minority)
open FiveProbes (five)
open Xinghan.Shadow (next)
variable {F₁ : (V → Bool) → Int}

open Xinghan.Fixed (pos)
open Xinghan.Shadow (atSeat)
open TriangleRatio (fixedEdge)
open MarkedFaces (fixedPairs edgeSum)
variable {us vs : List (Face V)} {i₁ i₂ i₃ : Seat}


def loss (s : List V) (D E : List (Edge V)) :=
  size s E ≤ size s D ∧ ∃ p ∈ switchCube s, kernel D p ∧ ¬ kernel E p

theorem lose (nd : s.Nodup) (a : inside s D) (b : inside s E) (f : flip D E x y z)
    (m : x ∈ s) (n : y ∈ s) (k : x ≠ y) (r : p ∈ switchCube s) (h : kernel D p)
    (u : p x = p y) (t : p x ≠ p z) : loss s D E := by
  have c := TriangleRatio.caught nd b a f.back r h u t
  have d := TriangleRatio.to_global b nd m n c
  refine ⟨FacePair.capacity b a nd f.back d,p,r,h,fun e => ?_⟩
  have j (q : V → Bool) (i : q ∈ switchCube s) : form (sides (x,y,z)) p q = 1 := by
    have v := (Alternating.iff_kernel b nd p).mp e q i
    rwa [f p q,(Alternating.iff_kernel a nd p).mp h q i,Int.one_mul] at v
  obtain ⟨q,i,l⟩ := cube_matches s fun j => decide (x=j)
  have w := j q i
  rw [FacePair.equal_first u,ite_eq_right t] at w
  simp [PairReading.read,l x m,l y n,k] at w

theorem isolate (w : Completion.scene G s v Y fs) (x : V) (h : ¬ exterior Y x) :
    ∃ p ∈ switchCube (s.erase v), kernel (fs.flatMap sides) p ∧
      ∀ j ∈ s.erase v, p j = decide (j=x) := by
  obtain ⟨p,m,k⟩ := cube_matches (s.erase v) fun j => decide (j=x)
  refine ⟨p,m,(constant w p).mpr ?_,k⟩
  have t (i : Seat) : Y i ∈ s.erase v := ((cut_support w.supp).2 _ _ (w.wheel.edge i)).1
  have q (i : Seat) : Y i ≠ x := fun e => h ⟨i,e.symm⟩
  intro i
  simp [k _ (t i),k _ (t .p),q]

theorem one_delete (w : Completion.scene G s v Y fs) (u : ts.Sublist fs)
    (c : CyclicFace fs x y z) (f : flip (fs.flatMap sides) (ts.flatMap sides) x y z) :
    loss (s.erase v) (fs.flatMap sides) (ts.flatMap sides) := by
  have a := MarkedFaces.disk_support w
  have b := BoundaryParity.supports w u
  have nd := w.supp.1.erase v
  have r := FiveProbes.triangle w (.inl c)
  obtain ⟨i,j⟩ := a x y (CutPath.mem c)
  have l := (a y z (CutPath.mem (Gauge.rotate c))).2
  have h : x ≠ y := fun e => (cut G v).irr _ (e ▸ r.1)
  have g : y ≠ z := fun e => (cut G v).irr _ (e ▸ r.2.1)
  have t : z ≠ x := fun e => (cut G v).irr _ (e ▸ r.2.2)
  by_cases e : exterior Y z
  · by_cases d : exterior Y x
    · obtain ⟨p,m,k,q⟩ := isolate w y (fun v => no_three w r ⟨d,v,e⟩)
      apply lose nd a b f.roll.roll l i t m k <;> simp [q _ i,q _ j,q _ l,h,Ne.symm g]
    obtain ⟨p,m,k,q⟩ := isolate w x d
    apply lose nd a b f.roll j l g m k <;> simp [q _ i,q _ j,q _ l,Ne.symm h,t]
  obtain ⟨p,m,k,q⟩ := isolate w z e
  apply lose nd a b f i j h m k <;> simp [q _ i,q _ j,q _ l,g,Ne.symm t]

end Xinghan.Joint.TopLayer
