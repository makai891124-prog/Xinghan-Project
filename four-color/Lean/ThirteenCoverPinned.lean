import ThirteenCoverTrim

/-! 避开一个点的非分离圈检验，等价地给出删点图上的整数势。 -/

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

theorem cut_travel (h : Travel (cut G x).edge a b D) :
    Travel G.edge a b D ∧ avoids D (fun i => i = x) := by
  induction h with
  | here => exact ⟨.here _,fun _ m => (List.not_mem_nil m).elim⟩
  | next e _ ih => exact ⟨.next e.1 ih.1,avoids_cons.mpr ⟨e.2.1,ih.2⟩⟩

theorem off_point (u : Supports G s) (r : resilient G s) (m : x ∈ s) (p : skew W)
    (test : ∀ D, peripheral G s D → x ∉ nodes D → total D W = 0) :
    Integrates (cut G x).edge W := by
  apply (potential_iff (fun _ _ => (cut G x).symm) p).mpr
  intro a D h
  have h₀ := cut_travel h
  exact test_at u r m (additive_zero p) test a D h₀.1 h₀.2

def pinned (G : Graph V) (W : V → V → Int) (o : V) (ψ : V → Int) :=
  ψ o = 0 ∧ ∀ i j, G.edge i j → W i j = ψ j - ψ i

theorem fix_root (k : Integrates G.edge W) (x : V) : ∃ ψ, pinned G W x ψ := by
  obtain ⟨ψ,e⟩ := k
  refine ⟨fun i => ψ i - ψ x,Int.sub_self _,fun i j h => ?_⟩
  dsimp only
  rw [e _ _ h]
  omega

theorem agrees {χ ψ : V → Int} (g : pinned (cut G x) W a ψ)
    (h : pinned (cut G y) W a χ)
    (m : Walk G.edge (fun i => i ≠ x ∧ i ≠ y) a b) : ψ b = χ b := by
  induction m with
  | start => exact g.1.trans h.1.symm
  | @step i j u e n ih =>
    have p := g.2 i j ⟨undirect e,u.ends.1,n.1⟩
    have q := h.2 i j ⟨undirect e,u.ends.2,n.2⟩
    omega

end Xinghan.Joint.Cover
