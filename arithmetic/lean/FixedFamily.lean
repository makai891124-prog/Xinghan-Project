import StarEcho
namespace Xinghan.StarBirth
open PrimeStep PeakDescent Orbit Absorb Relay Finset
open scoped Classical
variable {x y z u v a b i j q p d r t s m n k B D : ℕ}


def Same (x r : ℕ) := ∃ y ∈ kids r, Echo x (r-y)

theorem force_first (u : q.Prime) (v : 3 ≤ q) (B : ℕ) :
    ∃ x > B+q, Ray (x+q) x ∧ (∀ t < x+q, ¬Ray t x) := by
  have h := u.coprime_factorial_of_lt (show q-1 < q by omega)
  obtain ⟨p,l,g,k⟩ := Nat.forall_exists_prime_gt_and_modEq
    (2*B+3*q+6) (Nat.factorial_pos _).ne' h
  have z := (Nat.modEq_iff_dvd' (by omega : q ≤ p)).mp k.symm
  have op := g.eq_two_or_odd.resolve_left (by omega)
  have oq := u.eq_two_or_odd.resolve_left (by omega)
  let x := (p-q)/2
  have he : 2*x=p-q := by unfold x; omega
  refine ⟨x,by omega,⟨by omega,?_,?_⟩,?_⟩
  · rwa [show x+q+x=p by omega]
  · rwa [show x+q-x=q by omega]
  rintro t a ⟨b,c,_⟩
  have d : t-x ∣ 2*x := by
    rw [he]
    exact dvd_trans (Nat.dvd_factorial (by omega : 0<t-x) (by omega : t-x ≤ q-1)) z
  have j : t-x ∣ t+x := by
    rw [show t+x = 2*x+(t-x) by omega]
    exact dvd_add d (dvd_refl _)
  rcases (Nat.dvd_prime c).mp j with f|f <;> omega

theorem gap_family (a : ∀ r x, 2 < x → Ray r x →
    (∀ t < r, ¬Ray t x) → Same x r) (u : q.Prime) (v : 3 ≤ q) (B : ℕ) :
    ∃ b > B, b.Prime ∧ (b+2*q).Prime := by
  obtain ⟨x,h,k,f⟩ := force_first u v B
  obtain ⟨y,i,j⟩ := a _ x (by omega) k f
  have w : Ray (x+q) y := (mem_filter.mp i).2
  have := w.1
  rcases j with j|j
  · refine ⟨2*x-(x+q-y),by omega,j.2,?_⟩
    rw [show 2*x-(x+q-y)+2*q=x+q+y by omega]
    exact w.2.1
  have := j.1
  omega
end Xinghan.StarBirth

