import TreeOutside

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

open Socket
variable {P Q : Socket} {o z₁ z₂ : List Digit}

def commonRows (A B : Shape) := menu A ∩ menu B
def atRoot (A B : Shape) (d : Digit) := reports A d ∩ reports B d
def ways (A B : Shape) := (atRoot A B 0).card

lemma both_runs : x ∈ atRoot A B a ↔ Run A x a ∧ Run B x a := by
  rw [atRoot,Finset.mem_inter]
  exact ⟨fun ⟨u,v⟩ => ⟨reports_run u,reports_run v⟩,fun ⟨u,v⟩ => ⟨run_reports u,run_reports v⟩⟩

lemma rotate_digit (h : Run T x a) (b : Digit) :
    Run T (x.map (· + b)) (a+b) := by
  induction h with
  | tip => exact .tip _
  | @join l r p q m n k f g u v =>
    have e : -(m+b) - (n+b) = -m-n+b := by
      calc
        _ = -m-n+b-(b+b+b) := by abel
        _ = _ := by rw [thrice,sub_zero]
    rw [List.map_append,←e]
    exact .join u v (fun t => g (add_right_cancel t))

lemma atRoot_card (A B : Shape) (d : Digit) : (atRoot A B d).card = ways A B := by
  symm
  apply Finset.card_bij (fun p _ => p.map (· + d))
  · intro x h
    obtain ⟨u,v⟩ := both_runs.mp h
    apply both_runs.mpr
    simpa only [zero_add] using And.intro (rotate_digit u d) (rotate_digit v d)
  · intro x _ y _ e
    have p := congrArg (List.map (· + -d)) e
    simpa [List.map_map,Function.comp_def] using p
  intro y g
  obtain ⟨u,v⟩ := both_runs.mp g
  refine ⟨y.map (· + -d),both_runs.mpr ?_,by simp [List.map_map,Function.comp_def]⟩
  simpa using And.intro (rotate_digit u (-d)) (rotate_digit v (-d))

lemma common_witness : x ∈ commonRows A B ↔ ∃ d, x ∈ atRoot A B d := by
  simp only [commonRows,Finset.mem_inter,menu_iff,parses_run,both_runs]
  constructor
  · rintro ⟨⟨a,g⟩,⟨b,h⟩⟩
    obtain rfl := run_unique g h
    exact ⟨_,g,h⟩
  rintro ⟨d,g,h⟩
  exact ⟨⟨_,g⟩,⟨_,h⟩⟩

theorem overlap_ways (T U : Shape) : overlap T U = 3 * ways T U := by
  have e : commonRows T U = Finset.univ.biUnion (atRoot T U) := by
    ext w
    simp only [common_witness,Finset.mem_biUnion,Finset.mem_univ,true_and]
  have k : Set.PairwiseDisjoint (↑(Finset.univ : Finset Digit)) (atRoot T U) := by
    intro i _ j _ n
    change Disjoint (atRoot T U i) (atRoot T U j)
    rw [Finset.disjoint_left]
    exact fun _ g h => n (run_unique (both_runs.mp g).1 (both_runs.mp h).1)
  change (commonRows T U).card = _
  rw [e,Finset.card_biUnion k,Finset.sum_const_nat (fun i _ => atRoot_card T U i),
    Finset.card_univ,Fintype.card_fin]

lemma ways_positive : 0 < ways T U ↔ shared T U := by
  rw [←overlap_iff,overlap_ways]
  omega

end Canopy

end Xinghan.Plane
