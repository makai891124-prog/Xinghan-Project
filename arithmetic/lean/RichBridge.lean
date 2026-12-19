import RichTable
import LabelBridge
namespace Xinghan.StarBirth
open PrimeStep PeakDescent Orbit Absorb Relay Finset
open scoped Classical
set_option maxHeartbeats 1500000
variable {x y z u v a b i j q p d r t s m n k B D : ℕ}
variable {A U V T : Finset ℕ}


def strongPlan (R : ℕ → ℕ → Prop) (U V : Finset ℕ) (m k : ℕ) : Prop :=
  ∃ c : ℚ, ∃ t ≤ V.card, 0 < c ∧ c ≤ 1 ∧ 0 < V.card ∧ k ≤ V.card ∧
    (∀ x ∈ U, t+k ≤ copies R V x) ∧
    (U.card : ℚ) * (1-(1-c)*t/V.card)^k < c^m

theorem safe_table (R : ℕ → ℕ → Prop) (p : strongPlan R U V m k) :
    ∃ T ⊆ V, T.card = k ∧
      ∀ x ∈ U, ∀ E : Finset ℕ, E.card ≤ m → ∃ a ∈ T \ E, R x a := by
  obtain ⟨c,t,u,b,g,n,h,d,w⟩ := p
  obtain ⟨T,v,k1,s⟩ := rich R c b g u n h d w
  refine ⟨T,v,k1,fun x a E f => ?_⟩
  by_contra! l
  have j : T.filter (R x) ⊆ E := by
    intro i z
    obtain ⟨q,o⟩ := mem_filter.mp z
    by_contra e
    exact l i (mem_sdiff.mpr ⟨q,e⟩) o
  exact (s _ a).not_ge ((card_le_card j).trans f)

def OnShift (n d : ℕ) := (n+2*d).Prime

theorem shield {W : Finset ℕ}
    (b : ∀ x ∈ U, 2 < x ∧ x ≤ B)
    (first : ∀ x ∈ U, ∃ r, r ≤ 6*x ∧ FirstRay r x)
    (p : strongPlan Small U A m k)
    (v : strongPlan OnShift (Icc 0 (12*B) |>.filter (fun n => n%2=1)) W j t) :
    ∃ L ⊆ A, ∃ D ⊆ W, L.card = k ∧ D.card = t ∧
      ∀ x ∈ U, ∃ r, r ≤ 6*x ∧ FirstRay r x ∧ ∀ E F : Finset ℕ,
        E.card ≤ m → F.card ≤ j → Armed r x (L \ E) (D \ F) := by
  obtain ⟨L,l,n,u⟩ := safe_table Small p
  obtain ⟨D,h,a,c⟩ := safe_table OnShift v
  refine ⟨L,l,D,h,n,a,fun x g => ?_⟩
  obtain ⟨r,q,f⟩ := first _ g
  refine ⟨r,q,f,fun E F e z => (armed_equiv f ?_).mpr (u _ g E e)⟩
  intro i w s pr
  have := b _ g
  have := pr.eq_two_or_odd
  obtain ⟨d,y,dv⟩ := c (2*r-i) (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩) F z
  exact ⟨d,y,by rw [show 2*(r+d)-i=2*r-i+2*d by omega]; exact dv⟩

theorem rate_floor (R : ℕ → ℕ → Prop)
    (h : ∀ x ∈ U, m ≤ copies R T x) (b : ∀ i ∈ T, (U.filter (fun x => R x i)).card ≤ k) :
    U.card*m ≤ T.card*k := by
  have g : (∑ x ∈ U, copies R T x) = ∑ i ∈ T, (U.filter (fun x => R x i)).card := by
    simp only [copies,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
  have p := sum_le_sum h
  rw [g,sum_const,smul_eq_mul] at p
  exact p.trans ((sum_le_sum b).trans (by simp))

end Xinghan.StarBirth
