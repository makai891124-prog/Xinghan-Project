import FifteenSectorPascal

/-!
允许一个分量交换后幂次减少。在组内把较小指数的一边当起点就行。两个方向都保留。
-/
namespace Xinghan.Marked.Sector

/-- Clear negative exponents by shifting the whole group. For a legal
    shift this recursion only calls Pascal with nonnegative exponents. -/
def raw : List Int → Int → Nat → Bool
  | [],a,j => pascal a.toNat j
  | d::ds,a,j => raw ds a j ^^ raw ds (a+d) j

def base : List Int → Int
  | [] => 0
  | d::ds => min 0 d + base ds

def sizes (ds : List Int) := ds.map Int.natAbs

theorem offsets (ds : List Int) (a : Int) (h : 0≤a+base ds) :
    0≤a ∧ ∀ d ∈ ds, 0≤a+d := by
  induction ds generalizing a with
  | nil => simp [base] at h; simp [h]
  | cons d ds ih =>
    rw [base] at h
    obtain ⟨t,w⟩ := ih a (by omega)
    have := (ih (a+d) (by omega)).1
    simp [t,this];exact w

theorem orient_flip (ds : List Int) (a : Int) (j : Nat) (h : 0≤a+base ds) :
    raw ds a j = orbit (sizes ds) (a+base ds).toNat j := by
  induction ds generalizing a with
  | nil => simp [raw,orbit,sizes,base]
  | cons d ds ih =>
    rw [base] at h
    rw [raw,ih a (by omega),ih (a+d) (by omega)]
    simp only [base,sizes,List.map_cons,orbit]
    rcases Int.le_total 0 d with q|q
    · rw [show min 0 d=0 by omega,Int.zero_add,
        show (a+d+base ds).toNat=(a+base ds).toNat+d.natAbs by omega]
    rw [show min 0 d=d by omega,← Int.add_assoc,
      show (a+base ds).toNat=(a+d+base ds).toNat+d.natAbs by omega]
    exact Bool.xor_comm _ _

theorem odd_abs (d : Int) : d.natAbs%2=1 ↔ d%2=1 := by omega

theorem first_signed (ds : List Int) (a : Int) (j : Nat)
    (b : 0≤a+base ds) (h : j≤ds.length) :
    raw ds a j=true ↔ j=ds.length ∧ ∀ d ∈ ds, d%2=1 := by
  rw [orient_flip ds a j b,first_iff _ _ _ (by simpa [sizes] using h)]
  simp [sizes,odd_abs]

end Xinghan.Marked.Sector
