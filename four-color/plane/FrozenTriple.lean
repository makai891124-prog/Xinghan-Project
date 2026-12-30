import ThreeSides

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}
variable {f : V → Hue} {u v w : Hue} {A : Reduction.Graph V}

variable [Fintype V]

def singleRows (A : Reduction.Graph V) (x i : V) :=
  (everyRecord A x).filter (soleAt A x i)

lemma mem_single {g : V → Hue} : g ∈ singleRows A x i ↔ carries A x i g :=
  ⟨fun e => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp e).1).2,(Finset.mem_filter.mp e).2⟩,
   fun e => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.1⟩,e.2⟩⟩

theorem singles_closed (k : Shared A x i a b) : SideFamily A x i a (singleRows A x i) := by
  refine ⟨fun _ h => mem_single.mp h,?_⟩
  intro f hf v nv
  have t := mem_single.mp hf
  exact mem_single.mpr (carries_on t (edge_off k t).1 nv a)

theorem triple_count (z : CriticalNet R S) (k : Shared (asGraph z.simple) x i a b) (ne : a ≠ b) :
    (singleRows (asGraph z.simple) x i).card =
      3 * edgeWeight (asGraph z.simple) x i a b := by
  rw [three_sides z k ne (singles_closed k),edge_rows]
  congr 2
  ext f
  simp only [singleRows,flank,Finset.mem_filter,and_assoc]

/-- Freeze the actual fourth-colour set including the former blank. -/
def frozenRows (A : Reduction.Graph V) (x i : V) (w : Hue) (K : Finset V) :=
  (singleRows A x i).filter fun f => f i = w ∧ ∀ j, f j = w ↔ j ∈ K

theorem frozen_closed (k : Shared A x i a b) (w : Hue) (K : Finset V) :
    SideFamily A x i a (frozenRows A x i w K) := by
  refine ⟨fun _ h => mem_single.mp (Finset.mem_filter.mp h).1,?_⟩
  intro f hf v nv
  obtain ⟨m,rfl,t⟩ := Finset.mem_filter.mp hf
  have o := (edge_off k (mem_single.mp m)).1
  have stay := fun j => change_avoid A.edge x a j f o nv
  exact Finset.mem_filter.mpr ⟨(singles_closed k).closed _ m _ nv,(stay i).mpr rfl,
    fun j => (stay j).trans (t j)⟩

theorem frozen_triple (z : CriticalNet R S) (k : Shared (asGraph z.simple) x i a b)
    (ne : a ≠ b) (w : Hue) (K : Finset V) :
    (frozenRows (asGraph z.simple) x i w K).card =
      3 * ((frozenRows (asGraph z.simple) x i w K).filter fun f => f a = f b).card :=
  three_sides z k ne (frozen_closed k w K)

end Xinghan.Plane
