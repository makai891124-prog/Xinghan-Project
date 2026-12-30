import LinkedSum

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {u : I → V} {b : I → Bool} {A : V → V → Prop}
variable {f : V → Hue} {T : Tables V} {H E : Finset (V × V)}

def oppositeBand (f : V → Hue) (v : V) : Hue := (!(f v).1,(f v).2)

lemma opposite_twice (f : V → Hue) : oppositeBand (oppositeBand f) = f := by
  funext v
  simp [oppositeBand]

lemma opposite_ok (h : unlike E f) : unlike E (oppositeBand f) := by
  intro e p t
  apply h _ p
  have q := congrArg (fun k : Hue => (!k.1,k.2)) t
  simpa [oppositeBand] using q

lemma opposite_edges (E : Finset (V × V)) (f : V → Hue) :
    sameEdges E (firstMap (oppositeBand f)) = sameEdges E (firstMap f) := by
  ext e
  unfold sameEdges
  rw [Finset.mem_filter,Finset.mem_filter]
  simp only [firstMap,oppositeBand]
  cases (f e.1).1 <;> cases (f e.2).1 <;> simp

def bothKernel (w : I → Hue) := arcKernel w + arcKernel (oppositeBand w)

variable [Fintype V]

lemma other_link {v w : V} (m : f ∈ linkedRows E v w) :
    oppositeBand f ∈ linkedRows E v w := by
  obtain ⟨t,r⟩ := Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,opposite_ok (Finset.mem_filter.mp t).2⟩,
    by rw [sameChain,opposite_edges]; exact r⟩

theorem both_linked (z : diskOrderOn E u) (e : followsRim E u)
    (first : ∀ k, i ≤ k) (last : ∀ k, k ≤ j) :
    (∑ f ∈ linkedRows E (u i) (u j), bothKernel (f ∘ u)) =
      2 * ((validRows E).card : ℤ) := by
  simp only [bothKernel,Finset.sum_add_distrib]
  rw [two_mul,←kernel_linked z e first last]
  congr 1
  apply Finset.sum_nbij' oppositeBand oppositeBand (fun _ => other_link)
    (fun _ => other_link) (fun _ _ => opposite_twice _) (fun _ _ => opposite_twice _)
  intro f _
  rfl

theorem kernel_bound (z : diskOrderOn E u) (e : followsRim E u)
    (first : ∀ k, i ≤ k) (last : ∀ k, k ≤ j) (L : ℤ)
    (limit : ∀ w : I → Hue, bothKernel w ≤ L) :
    2 * ((validRows E).card : ℤ) ≤ ((linkedRows E (u i) (u j)).card : ℤ) * L := by
  rw [←both_linked z e first last]
  calc
    _ ≤ ∑ _f ∈ linkedRows E (u i) (u j), L := Finset.sum_le_sum (fun f _ => limit (f ∘ u))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

end Xinghan.Plane
