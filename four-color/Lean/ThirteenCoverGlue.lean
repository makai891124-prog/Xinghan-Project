import ThirteenCoverPinned

/-! 多个删点图以同一外点归零。删去两点后的连通性使所有势在交叠处一致。 -/

namespace Xinghan.Joint.Cover

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse Xinghan.Joint.Excursion
open Xinghan.Joint.FillRim (triangular)
variable {K M R : V → Prop} {m n : V}

open Xinghan.Joint.Meetings
open Xinghan.Joint.Crossing (skew)
open Xinghan.Flux (Integrates)
variable {rows : List (List (Edge V))}

def ample (s : List V) (o : V) (S : V → Prop) :=
  o ∈ s ∧ ¬S o ∧ (∀ i, S i → i ∈ s) ∧ ∀ i j, ∃ k, S k ∧ i ≠ k ∧ j ≠ k

theorem glue (u : Supports G s) (r : resilient G s) (t : ample s a S)
    (k : ∀ i, S i → Integrates (cut G i).edge W) : Integrates G.edge W := by
  let f := fun i => choose (t.2.2.2 i i)
  have use (i) : S (f i) ∧ i ≠ f i := by
    have h := choose_spec (t.2.2.2 i i)
    exact ⟨h.1,h.2.1⟩
  let g := fun i (v : S i) => choose (fix_root (k i v) a)
  have bind (i) (w : S i) : pinned (cut G i) W a (g i w) := choose_spec (fix_root (k i w) a)
  let ψ := fun i => g (f i) (use i).1 i
  have eq (i z) (m : i ∈ s) (v : S z) (n : i ≠ z) : ψ i = g z v i :=
    agrees (ψ := g (f i) (use i).1) (bind _ (use i).1) (bind _ v)
      (r _ _ _ _ t.1 m (fun l => t.2.1 (l.symm ▸ (use i).1))
        (fun l => t.2.1 (l.symm ▸ v)) (use i).2 n)
  refine ⟨ψ,?_⟩
  intro i j e
  obtain ⟨z,v,b,c⟩ := t.2.2.2 i j
  rw [eq _ _ (u.2 _ _ e).1 v b,eq _ _ (u.2 _ _ e).2 v c]
  exact (bind z v).2 i j ⟨e,b,c⟩

theorem detect (u : Supports G s) (r : resilient G s) (t : ample s a S)
    (p : skew W) (bad : ¬Integrates G.edge W) :
    ∃ D, peripheral G s D ∧ total D W ≠ 0 ∧ ∃ i, S i ∧ i ∉ nodes D := by
  apply Classical.byContradiction
  intro no
  exact bad (glue u r t (fun i h => off_point u r (t.2.2.1 i h) p
    fun D k m => Classical.byContradiction fun b => no ⟨D,k,b,i,h,m⟩))

theorem neighbors_ample (u : Supports G s) (g : broad G s) (m : a ∈ s) :
    ample s a (G.edge a) := by
  refine ⟨m,G.irr _,fun i n => (u.2 _ _ n).2,?_⟩
  intro i j
  obtain ⟨z,q,e,f⟩ := g _ m i j
  exact ⟨z,q,e.symm,f.symm⟩

end Xinghan.Joint.Cover
