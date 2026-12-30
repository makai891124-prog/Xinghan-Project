import OneError

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {A : Reduction.Graph V} {x i a b : V} {f : V → Hue}

structure Shared (A : Reduction.Graph V) (x i a b : V) : Prop where
  xi : A.edge x i
  xa : A.edge x a
  xb : A.edge x b
  ia : A.edge i a
  ib : A.edge i b

lemma pass_flank (e : Shared A x i a b) (h : Fixed.Good A x f) (p : flank A x i a b f) :
    Fixed.Good A i (passBlank x i f) ∧ flank A i x a b (passBlank x i f) := by
  have n := undirected_graph A
  obtain ⟨u,v⟩ := pass_good e.xi h p.1
  refine ⟨u,v,?_⟩
  simp only [passBlank,comp_apply,
    Equiv.swap_apply_of_ne_of_ne (n.diff _ _ e.xa).symm (n.diff _ _ e.ia).symm,
    Equiv.swap_apply_of_ne_of_ne (n.diff _ _ e.xb).symm (n.diff _ _ e.ib).symm]
  exact p.2

variable [Fintype V]

/-- Each edge error is counted once for every possible value in the blank.
    The same multiplicity is used at both ends. -/
def edgeWeight (A : Reduction.Graph V) (x i a b : V) :=
  ∑ f ∈ everyRecord A x, tally (flank A x i a b f)

lemma edge_rows (A : Reduction.Graph V) (x i a b : V) :
    edgeWeight A x i a b =
    ((everyRecord A x).filter (flank A x i a b)).card := by
  rw [edgeWeight,Finset.card_filter]
  rfl

lemma edge_rises (e : Shared A x i a b) : edgeWeight A x i a b ≤ edgeWeight A i x a b := by
  rw [edge_rows,edge_rows]
  apply Finset.card_le_card_of_injOn (passBlank x i)
  · intro f hf
    obtain ⟨h,p⟩ := Finset.mem_filter.mp hf
    obtain ⟨u,v⟩ := pass_flank e ((whole_stable A x).valid _ h) p
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩,v⟩
  · intro f _ g _ same
    exact (reverse_blank _ _ _).symm.trans
      ((congrArg (passBlank i x) same).trans (reverse_blank _ _ _))

theorem common_weight (e : Shared A x i a b) :
    edgeWeight A x i a b = edgeWeight A i x a b :=
  Nat.le_antisymm (edge_rises e) (edge_rises ⟨A.symm e.xi,e.ia,e.ib,e.xa,e.xb⟩)

lemma weight_order (A : Reduction.Graph V) (x i a b : V) :
    edgeWeight A x i a b = edgeWeight A x i b a := by
  unfold edgeWeight
  apply Finset.sum_congr rfl
  intro f _
  unfold flank
  rw [eq_comm (a:=f a)]

end Xinghan.Plane
