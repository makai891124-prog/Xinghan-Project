import BlockMiss
import RichBridge
namespace Xinghan.StarBirth
open PrimeStep PeakDescent Orbit Absorb Relay Finset
open scoped Classical
set_option maxHeartbeats 1500000
variable {x y z u v a b i j q p d r t s m n k B D : ℕ}
variable {A U V T : Finset ℕ}


/-- One pair means one prewired label and one shift. -/
def Wire (P a d q : ℕ) :=
  ∃ x, 2*x+q = P ∧ FirstRay (x+q) x ∧ Small x a ∧ (2*(x+q+d)-a).Prime

theorem collision (h : Wire p a d q) :
    p.Prime ∧ (p-(q+a)).Prime ∧ (p+q+2*d-a).Prime ∧
    p-(q+a)<p ∧ p-(q+a)<p+q+2*d-a ∧
    (p+q+2*d-a=p ↔ q+2*d=a) := by
  obtain ⟨x,z,f,l,k⟩ := h
  have := l.2.1
  have := f.2.1.1
  subst p
  refine ⟨?_,?_,?_,by omega,by omega,by omega⟩
  · rw [show 2*x+q = x+q+x by omega]
    exact f.2.1.2.1
  · rw [show 2*x+q-(q+a)=2*x-a by omega]
    exact l.2.2.2
  rw [show 2*x+q+q+2*d-a=2*(x+q+d)-a by omega]
  exact k

theorem self_pick (f : FirstRay (x+q) x) (v : Small x a) (c : q+2*d=a) :
    Wire (2*x+q) a d q := by
  refine ⟨x,rfl,f,v,?_⟩
  rw [show 2*(x+q+d)-a=x+q+x by omega]
  exact f.2.1.2.1

theorem single_bill
    (cost : ∀ q ∈ U, (V.filter fun p => Wire p a d q).card ≤
      if q+2*d=a then b else k) :
    (∑ q ∈ U, (V.filter fun p => Wire p a d q).card) ≤ U.card*k+b := by
  let g := fun q : ℕ => if q=a-2*d then b else 0
  have h : ∀ q ∈ U, (V.filter fun p => Wire p a d q).card ≤ k+g q := by
    intro q i
    have := cost q i
    unfold g
    split_ifs at * <;> omega
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  have : ∑ q ∈ U, g q ≤ b := by
    simp only [g,sum_ite_eq']
    split <;> omega
  exact Nat.add_le_add_left this _

theorem wire_budget (E : Finset (ℕ × ℕ))
    (cost : ∀ e ∈ E, ∀ q ∈ U, (V.filter fun p => Wire p e.1 e.2 q).card ≤
      if q+2*e.2=e.1 then b else k)
    (need : ∀ q ∈ U, m ≤ (V.filter fun p => ∃ e ∈ E, Wire p e.1 e.2 q).card) :
    U.card*m ≤ E.card*(U.card*k+b) := by
  have u : ∀ q ∈ U, m ≤ ∑ e ∈ E, (V.filter fun p => Wire p e.1 e.2 q).card := by
    intro q i
    have w : (V.filter fun p => ∃ e ∈ E, Wire p e.1 e.2 q) ⊆
        E.biUnion (fun e => V.filter fun p => Wire p e.1 e.2 q) := by
      intro p z
      obtain ⟨y,e,d,r⟩ := mem_filter.mp z
      exact mem_biUnion.mpr ⟨e,d,mem_filter.mpr ⟨y,r⟩⟩
    exact (need q i).trans ((card_le_card w).trans card_biUnion_le)
  have g := sum_le_sum u
  rw [sum_const,smul_eq_mul,sum_comm] at g
  exact g.trans ((sum_le_sum (s:=E) (fun e i => single_bill (cost e i))).trans (by simp))

end Xinghan.StarBirth
