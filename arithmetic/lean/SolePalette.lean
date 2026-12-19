import SoleBridge

namespace Xinghan.Pedigree
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset Force Recede Near
open scoped Classical
variable {S P : ℕ → Prop} {x y u v r s t p q m n k h B H a b l M : ℕ}
variable {U V F T J Z : Finset ℕ}

/-- Half shifts i,j produce the two prime labels n+2i,n+2j.
    The guard B keeps every shifted subtrahend nonnegative. -/
structure Palette (T : Finset ℕ) (P : ℕ → Prop) (b B : ℕ) : Prop where
  guard : ∀ i ∈ T, B ≤ i
  differences : ∀ i ∈ T, ∀ j ∈ T, i < j →
    j-i ≤ b ∧ Ground (j-i) ∧ P (j-i)
  sidon : ∀ i ∈ T, ∀ j ∈ T, i < j → ∀ u ∈ T, ∀ v ∈ T,
    u ≤ v → u+v=i+j → i=u ∧ j=v

def Protected (T : Finset ℕ) (x : ℕ) := ∃ i ∈ T, x = 2*i

def Barred (T : Finset ℕ) (b B s : ℕ) :=
  ¬Protected T s ∧ ∃ i ∈ T, ∃ j ∈ T, i < j ∧
    ∃ x ≤ B, (x ≤ b ∨ ¬Ground x) ∧ (s=i+j-x ∨ s=i+j+x)

def Killed (T : Finset ℕ) (b B n : ℕ) :=
  ∀ s, Barred T b B s → ∃ p, 1<p ∧ p<n+s ∧ p ∣ n+s

theorem blocked (u : Killed T b B n) (v : Barred T b B s) : ¬(n+s).Prime := by
  obtain ⟨p,g,l,d⟩ := u s v
  intro h
  rcases (Nat.dvd_prime h).mp d with z | z <;> omega

theorem isolate (p : Palette T P b B) (u : Killed T b B n)
    (i : x ∈ T) (j : y ∈ T) (l : x < y)
    (d : t ≤ B) (a : t ≤ b ∨ ¬Ground t) (f : Ray (n+(x+y)) t) :
    t = y-x := by
  obtain ⟨_,h,g⟩ := f
  have v := p.guard x i
  have r : Protected T (x+y-t) := by
    by_contra w
    exact blocked u ⟨w,x,i,y,j,l,t,d,a,.inl rfl⟩ (by convert g using 1; omega)
  have s : Protected T (x+y+t) := by
    by_contra w
    exact blocked u ⟨w,x,i,y,j,l,t,d,a,.inr rfl⟩ (by convert h using 1; omega)
  obtain ⟨k,m,c⟩ := r
  obtain ⟨q,e,o⟩ := s
  obtain ⟨z,z'⟩ := p.sidon _ i _ j l _ m _ e (by omega) (by omega)
  omega

theorem one_small (p : Palette T P b B) (u : Killed T b B n) (hn : 3 ≤ n)
    (i : x ∈ T) (j : y ∈ T) (l : x < y) (w : b ≤ B)
    (g : (n+2*x).Prime) (v : (n+2*y).Prime) :
    Fall (n+(x+y)) (y-x) ∧ y-x ≤ b ∧ Ground (y-x) ∧ P (y-x) ∧
    (∀ t ≤ b, Fall (n+(x+y)) t → t=y-x) ∧ Clear B (n+(x+y)) := by
  have z : 2 < n+(x+y) := by omega
  obtain ⟨k,d,h⟩ := p.differences _ i _ j l
  refine ⟨(ray_iff z).mp ⟨by omega,by convert v using 1; omega,
    by convert g using 1; omega⟩,k,d,h,?_,?_⟩
  · exact fun t a f => isolate p u i j l (a.trans w) (.inl a) ((ray_iff z).mpr f)
  intro t a f
  by_contra e
  exact e ((isolate p u i j l a (.inr e) ((ray_iff z).mpr f)).symm ▸ d)

theorem direct_conflict (q : UnseenBelow P m H) (k : y < H) (i : P y)
    (f : Fall r y) (c : Clear B r) (g : 0 < m)
    (x0 : Only m x) (e : Fall r x) :
    B < x ∧ Fracture m r :=
  ⟨lt_of_not_ge (fun l => x0.not_ground g (c _ l e)), transfer q k i x0 e f⟩

end Xinghan.Pedigree
#print axioms Xinghan.Pedigree.Only.ends
#print axioms Xinghan.Pedigree.Only.below
#print axioms Xinghan.Pedigree.Only.criterion
#print axioms Xinghan.Pedigree.Only.unique
#print axioms Xinghan.Pedigree.Only.terminal
#print axioms Xinghan.Pedigree.Only.not_ground
#print axioms Xinghan.Pedigree.Both.up
#print axioms Xinghan.Pedigree.Fracture.exit
#print axioms Xinghan.Pedigree.Fracture.bad
#print axioms Xinghan.Pedigree.exit_mixed
#print axioms Xinghan.Pedigree.split_or_pass
#print axioms Xinghan.Pedigree.mixed_iff
#print axioms Xinghan.Pedigree.first_true
#print axioms Xinghan.Pedigree.compelled
#print axioms Xinghan.Pedigree.terminal_bridge
#print axioms Xinghan.Pedigree.Entry.unseen
#print axioms Xinghan.Pedigree.first_contact
#print axioms Xinghan.Pedigree.transfer
#print axioms Xinghan.Pedigree.fan
#print axioms Xinghan.Pedigree.higher
#print axioms Xinghan.Pedigree.clear_join
#print axioms Xinghan.Pedigree.fixed_failures
#print axioms Xinghan.Pedigree.rich
#print axioms Xinghan.Pedigree.blocked
#print axioms Xinghan.Pedigree.isolate
#print axioms Xinghan.Pedigree.one_small
#print axioms Xinghan.Pedigree.direct_conflict
