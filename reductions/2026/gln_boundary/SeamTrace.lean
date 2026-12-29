import SeamRoute
import SeamLadder
import SeamDual

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)

open Classical

/-! The two ends of a chain receive nonzero colours a and b. walkWeight
    puts two dots on every exposed strand. The closing trace of the
    chain is the pointwise product with the programmed two-dot cap. -/
def walkWeight (a b : D) (x : Word n) : K :=
  if p.route (p.c a) (List.ofFn x) (p.c b) then p.twist x ^ 2 else 0

def faceWeight (x : Word n) := ∑ a, p.walkWeight a a x

lemma faceWeight_on : p.OnFace (p.faceWeight (n := n)) := by
  intro x hx
  by_contra hh
  apply hx
  exact Finset.sum_eq_zero fun a _ => ite_eq_right (fun h => hh ⟨_,h⟩)

lemma twist_push (x : Word n) (a : D) : p.twist (push a x) = p.c a * p.twist x := by
  simp only [twist, Fin.prod_univ_succ,push_zero,push_succ]

lemma walk_push (a b z : D) (x : Word n) :
    p.walkWeight a b (push z x) =
      ∑ u, if p.c a + p.c z = p.c u then p.c z ^ 2 * p.walkWeight u b x else 0 := by
  rw [walkWeight,list_push,route,p.twist_push,mul_pow]
  by_cases hs : p.c a + p.c z = 0
  · have hn : ∀ u, p.c a + p.c z ≠ p.c u := fun u => by rw [hs]; exact Ne.symm (p.nz u)
    have hh : ¬p.route (p.c a+p.c z) (List.ofFn x) (p.c b) := by
      rw [hs]
      cases List.ofFn x <;> simp [route]
    simp [hh,hn]
  obtain ⟨u,hu⟩ := p.onto _ hs
  rw [Fintype.sum_eq_single u]
  · rw [ite_eq_left hu.symm,← hu,walkWeight]
    simp [p.nz,mul_ite]
  · intro i hi
    exact ite_eq_right (fun h => hi (p.injective (h.symm.trans hu.symm)))

def chain (d : Word n) (a b : D) : K := p.moment (p.walkWeight a b) d

lemma chain_nil (d : Word 0) (a b : D) :
    p.chain d a b = if a=b then 1 else 0 := by
  simp [chain,moment,walkWeight,route,p.nz,p.injective.eq_iff,mark,twist]

def step (q a u : D) := (p.c a + p.c u) ^ (2+q.val)

lemma strand (q a u : D) (w : K) :
    (∑ z, if p.c a + p.c z = p.c u then p.c z ^ (2+q.val) * w else 0) =
    p.step q a u * w := by
  have eq (z : D) : p.c a + p.c z = p.c u ↔ p.c z = p.c a + p.c u := by
    rw [← p.add_zero_iff (p.c a + _),← p.add_zero_iff (p.c z),add_comm (p.c a) (p.c z),
      add_assoc]
  simp only [eq]
  by_cases h : p.c a + p.c u = 0
  · simp [step,h,p.nz]
  obtain ⟨z,hz⟩ := p.onto _ h
  rw [step,← hz]
  simp [p.injective.eq_iff]

lemma chain_cons (d : Word n) (q a b : D) :
    p.chain (push q d) a b = ∑ u, p.step q a u * p.chain d u b := by
  simp only [chain,moment]
  rw [sum_push, Finset.sum_comm (f := fun z x =>
    p.walkWeight a b (push z x) * p.mark (push q d) (push z x))]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun u x => p.step q a u * (p.walkWeight u b x * p.mark d x))]
  apply Finset.sum_congr rfl
  intro x _
  simp only [p.walk_push,p.mark_push,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [← p.strand]
  apply Finset.sum_congr rfl
  intro z _
  split
  · rw [pow_add]; ring
  · rw [zero_mul]

lemma closed_chain (d : Word n) : p.moment p.faceWeight d = ∑ a, p.chain d a a := by
  simp only [moment,faceWeight,chain,Finset.sum_mul]
  rw [Finset.sum_comm]

end Palette
end Xinghan.Boundary
