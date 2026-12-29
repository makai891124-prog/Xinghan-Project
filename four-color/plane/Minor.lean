import Leading

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {I R : Type}


def twice (A : R → I → Digit) : List R → List (I → Digit)
  | [] => []
  | r :: l => A r :: A r :: twice A l

def testRows [Fintype I] (A : R → I → Digit) (c : R → Digit) : List R → List (Term I)
  | [] => []
  | r :: l => affine (A r) (1 - c r) :: affine (A r) (2 - c r) :: testRows A c l

lemma one_row : ∀ a c d : Digit,
    (a + (1 - c)) * ((a + (2 - c)) * d) ≠ 0 ↔ a = c ∧ d ≠ 0 := by decide

/-- A top-degree certificate. Names of rows and columns encode labelled
    positions, so no cancellation or deduplication of equal rows is done. -/
def Certificate (A : R → I → Digit) (r : List R) : Prop :=
  ∃ l : List I, l.Nodup ∧ l.length = 2 * r.length ∧ perm l (twice A r) ≠ 0

variable [Fintype I] (A : R → I → Digit) (c : R → Digit)

lemma tops (r : List R) : (testRows A c r).map Term.coeff = twice A r := by
  induction r with
  | nil => rfl
  | cons a r ih => simp only [testRows,List.map_cons,ih,twice,affine]

lemma test_length (r : List R) : (testRows A c r).length = 2 * r.length := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [testRows,List.length_cons,List.length_cons,ih,List.length_cons]
    omega

lemma test_good (r : List R) (l : List I) : ∀ u ∈ testRows A c r, AffineOn u l := by
  induction r with
  | nil => simp [testRows]
  | cons a r ih =>
    intro u h
    rw [testRows,List.mem_cons,List.mem_cons] at h
    rcases h with rfl|rfl|h
    · exact affine_good _ _ _
    · exact affine_good _ _ _
    · exact ih _ h

theorem test_correct (r : List R) (s : I → Digit) :
    product (testRows A c r) s ≠ 0 ↔ ∀ x ∈ r, dot (A x) s = c x := by
  induction r with
  | nil =>
    simp only [testRows,product,List.map_nil,List.prod_nil]
    exact iff_of_true (by decide) (by simp)
  | cons a r ih =>
    change (dot (A a) s + (1-c a)) *
      ((dot (A a) s + (2-c a)) * product (testRows A c r) s) ≠ 0 ↔ _
    rw [one_row,ih]
    simp

theorem top_test (r : List R) (l : List I) (nd : l.Nodup)
    (size : l.length = 2 * r.length) (s : I → Digit) :
    mixed l (product (testRows A c r)) s = perm l (twice A r) := by
  rw [mixed_permanent l nd _ ((test_length A c r).trans size.symm) (test_good A c r l),
    tops]

/-- Same minor, *every* target. Signs not in the minor can start at
    arbitrary live values and are left undisturbed. -/
theorem prescribe (r : List R) {l : List I} (nd : l.Nodup)
    (size : l.length = 2 * r.length) (cert : perm l (twice A r) ≠ 0)
    {s : I → Digit} (hs : Live s) :
    ∃ t, Live t ∧ (∀ x ∈ r, dot (A x) t = c x) ∧ ∀ i, i ∉ l → t i = s i := by
  have h : mixed l (product (testRows A c r)) s ≠ 0 := by
    rwa [top_test A c r l nd size]
  obtain ⟨t,ht,hw,hk⟩ := mixed_witness l hs h
  exact ⟨t,ht,(test_correct A c r t).mp hw,hk⟩

theorem realize {r : List R} (cert : Certificate A r) :
    ∃ t, Live t ∧ ∀ x ∈ r, dot (A x) t = c x := by
  obtain ⟨l,nd,sz,hn⟩ := cert
  have h : Live (fun _ : I => 1) := fun _ => (show (1 : Digit) ≠ 0 by decide)
  obtain ⟨t,ht,hv,_⟩ := prescribe A c r nd sz hn h
  exact ⟨t,ht,hv⟩

/-- Exact criterion, including all lower orders. A missing top minor
    alone gives no obstruction to realizing a particular target. -/
theorem coefficient_iff (r : List R) {s : I → Digit} (hs : Live s)
    (l : List I) (all : ∀ i, i ∈ l) :
    (∃ t, Live t ∧ ∀ x ∈ r, dot (A x) t = c x) ↔
      ∃ q, q.Sublist l ∧ mixed q (product (testRows A c r)) s ≠ 0 := by
  rw [← mixed_exact _ hs l all]
  simp only [test_correct]

end Xinghan.Plane
