import SoleAncestor
namespace Xinghan.Relay
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset Force Recede Near Pedigree
open scoped Classical
variable {x y u v r s t p q m n k h B H R d a b i j l M : ℕ}
variable {A V U F T J Z : Finset ℕ}


def Roth (M h : ℕ) := ∀ A : Finset ℕ, A ⊆ range M →
   (∀ i ∈ A, ∀ j ∈ A, ∀ l ∈ A, i < j → i+l = j+j → False) → A.card ≤ h

/-- Every nontrivial three-term progression through x has its step in F x. -/
def Captures (A : Finset ℕ) (F : ℕ → Finset ℕ) :=
  ∀ x ∈ A, ∀ d, 0 < d → d ≤ x → x-d ∈ A → x+d ∈ A → d ∈ F x

def Safe (M s : ℕ) (F : Finset ℕ) := ∀ i < M, 0 < i → i*s ∉ F

theorem unsafe_count (c : F.card ≤ k) :
    ((Icc 1 B).filter (fun s => ¬Safe M s F)).card ≤ M*k := by
  have v : (Icc 1 B).filter (fun s => ¬Safe M s F) ⊆
      ((range M) ×ˢ F).image (fun e => e.2/e.1) := by
    intro t h
    have g := (mem_filter.mp h).2
    unfold Safe at g
    push Not at g
    obtain ⟨i,w,p,j⟩ := g
    exact mem_image.mpr ⟨(i,i*t),mem_product.mpr ⟨mem_range.mpr w,j⟩,Nat.mul_div_cancel_left t p⟩
  apply ((card_le_card v).trans card_image_le).trans
  rw [card_product,card_range]
  exact Nat.mul_le_mul_left _ c

variable {F₀ : ℕ → Finset ℕ}

theorem slice_bound (z : Roth M h) (g : Captures A F₀) (u : 0 < s)
    (b : V ⊆ A) (w : ∀ x ∈ V, Safe M s (F₀ x)) (t : ℕ) :
    (((V ×ˢ range M).filter (fun e => e.1 + e.2*s = t))).card ≤ h := by
  let D := (V ×ˢ range M).filter (fun e => e.1 + e.2*s = t)
  have unpack : ∀ e : ℕ × ℕ, e ∈ D → e.1 ∈ V ∧ e.2 < M ∧ e.1+e.2*s=t := by
    intro e p
    obtain ⟨q,f⟩ := mem_filter.mp p
    exact ⟨(mem_product.mp q).1,mem_range.mp (mem_product.mp q).2,f⟩
  have inj : Set.InjOn Prod.snd (D : Set (ℕ × ℕ)) := by
    intro a ha b hb h
    have e := (unpack a ha).2.2
    have f := (unpack b hb).2.2
    rw [h] at e
    exact Prod.ext (by omega) h
  change D.card ≤ h
  rw [← card_image_of_injOn inj]
  apply z
  · intro i q
    obtain ⟨e,p,rfl⟩ := mem_image.mp q
    exact mem_range.mpr (unpack e p).2.1
  intro i p j q l r ij eq
  obtain ⟨e,a,rfl⟩ := mem_image.mp p
  obtain ⟨f,c,rfl⟩ := mem_image.mp q
  obtain ⟨g',d,rfl⟩ := mem_image.mp r
  obtain ⟨m,_,m'⟩ := unpack _ a
  obtain ⟨n,bn,n'⟩ := unpack _ c
  obtain ⟨o,_,o'⟩ := unpack _ d
  let v := f.2-e.2
  have vp : 0 < v := by unfold v;omega
  have fe : f.2*s=e.2*s+v*s := by rw [← add_mul,show e.2+v=f.2 by unfold v;omega]
  have ge : g'.2*s=f.2*s+v*s := by rw [← add_mul,show f.2+v=g'.2 by unfold v;omega]
  apply w _ n v (by unfold v;omega) vp
  exact g _ (b n) _ (Nat.mul_pos vp u) (by omega)
    (by rw [show f.1-v*s=g'.1 by omega]; exact b o)
    (by rw [show f.1+v*s=e.1 by omega]; exact b m)

theorem safe_upper (z : Roth M h) (g : Captures A F₀) (a : A ⊆ range R)
    (u : 0 < s) (e : s ≤ B) :
    ((A.filter fun x => Safe M s (F₀ x)).card)*M ≤ (R+M*B)*h := by
  let V := A.filter fun x => Safe M s (F₀ x)
  have l : V ⊆ A := filter_subset _ A
  have v : ∀ x ∈ V, Safe M s (F₀ x) := fun _ k => (mem_filter.mp k).2
  have t : ((V ×ˢ range M : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).MapsTo
      (fun p => p.1+p.2*s) (range (R+M*B) : Finset ℕ) := by
    intro p j
    obtain ⟨b,c⟩ := mem_product.mp j
    exact mem_range.mpr (Nat.add_lt_add_of_lt_of_le (mem_range.mp (a (l b)))
      (Nat.mul_le_mul (mem_range.mp c).le e))
  change V.card*M ≤ _
  rw [show V.card*M=(V ×ˢ range M).card by simp,card_eq_sum_card_fiberwise t]
  exact (sum_le_sum (fun i _ => slice_bound z g u l v i)).trans (by simp)

end Xinghan.Relay
