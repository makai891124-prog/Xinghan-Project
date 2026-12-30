import TreeDensity

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {u v : List Bool} {d f : Bool} {G H : Finset Shape}

/-- Addresses in an ordered tree. In all-nodes mode count both
    internal positions and leaves. In tips mode count only leaves. -/
def branches (V W : Finset (List Bool)) :=
  V.image (false :: ·) ∪ W.image (true :: ·)

def spots (allNodes : Bool) : Shape → Finset (List Bool)
  | leaf => {[]}
  | fork l r =>
    let b := branches (spots allNodes l) (spots allNodes r)
    if allNodes then insert [] b else b

lemma head_spot (d : Bool) (l r : Shape) : [] ∈ spots d (fork l r) ↔ d = true := by
  cases d <;> simp [spots,branches]

lemma down_l (d : Bool) (l r : Shape) (u : List Bool) :
    false :: u ∈ spots d (fork l r) ↔ u ∈ spots d l := by
  cases d <;> simp [spots,branches]

lemma down_r (d : Bool) (l r : Shape) (u : List Bool) :
    true :: u ∈ spots d (fork l r) ↔ u ∈ spots d r := by
  cases d <;> simp [spots,branches]

lemma branches_count (V W : Finset (List Bool)) : (branches V W).card = V.card + W.card := by
  have d : Disjoint (V.image (false :: ·)) (W.image (true :: ·)) := by
    rw [Finset.disjoint_left]
    intro x f h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp f
    simp at h
  have i (d : Bool) : Injective (d :: · : List Bool → List Bool) :=
    fun _ _ k => (List.cons.inj k).2
  rw [branches,Finset.card_union_of_disjoint d,
    Finset.card_image_of_injective _ (i _),Finset.card_image_of_injective _ (i _)]

lemma count_spots (T : Shape) :
    (spots false T).card = deg T + 1 ∧ (spots true T).card = 2 * deg T + 1 := by
  induction T with
  | leaf => simp [spots,deg]
  | fork l r il ir =>
    have g : [] ∉ branches (spots true l) (spots true r) := by simp [branches]
    simp only [spots,Bool.false_eq_true,ite_false,ite_true,Finset.card_insert_of_notMem g,
      branches_count,il.1,il.2,ir.1,ir.2,deg]
    omega

end Canopy

end Xinghan.Plane
