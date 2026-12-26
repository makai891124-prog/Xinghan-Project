import TenCycle
import TenLocal

/-!
# 从时刻圆到分段表示

中心三点切出长度分别为二、三、二的三个空档。相邻时刻集的点
必须落在这些空档中。稀疏条件保证每档至多一点，覆盖条件要求中档非空。
-/

namespace Xinghan.Ten

open Classical
open Xinghan.TenLocal (Part)

variable {U V T : Stamp} {j : Time} {P Q : Part} {a b : Int}

def Includes (U : Stamp) (a : Int) := ∃ i : Time, U i ∧ (i.val : Int) = a

theorem includes_val (U : Stamp) (i : Time) : Includes U i.val ↔ U i := by
  constructor
  · rintro ⟨k,h,e⟩
    exact (show k = i from Fin.ext (by omega)) ▸ h
  · exact fun h => ⟨i,h,rfl⟩

theorem gap_bound (sp : Sparse U) (ha : Includes U a) (hb : Includes U b) (lt : a < b) :
    a + 3 ≤ b ∧ b + 3 ≤ a + 10 := by
  obtain ⟨i,h,rfl⟩ := ha
  obtain ⟨k,g,rfl⟩ := hb
  have sep (u v : Time) (m : U u) (n : U v) :
      v.val ≠ (u.val + 1) % 10 ∧ v.val ≠ (u.val + 2) % 10 := by
    have p : v ≠ u + 1 := fun e => (sp u m).1 (e ▸ n)
    have q : v ≠ u + 2 := fun e => (sp u m).2 (e ▸ n)
    exact ⟨fun e => p (Fin.ext e),fun e => q (Fin.ext e)⟩
  have r := sep i k h g
  have s := sep k i g h
  omega

theorem unique_in_gap (sp : Sparse U) (ha : Includes U a) (hb : Includes U b)
    (small : b ≤ a + 2) (small' : a ≤ b + 2) : a = b := by
  have xy := gap_bound sp ha hb
  have yx := gap_bound sp hb ha
  omega

theorem side_point (sp : Sparse U) (k : Int) :
    ∃ a, (a = -1 ∨ (k ≤ a ∧ a ≤ k+1 ∧ Includes U a)) ∧
      ∀ b, Includes U b → k ≤ b → b ≤ k + 1 → b = a := by
  by_cases h : ∃ a, k ≤ a ∧ a ≤ k + 1 ∧ Includes U a
  · obtain ⟨a,m,n,p⟩ := h
    exact ⟨a,.inr ⟨m,n,p⟩,fun b q _ _ => unique_in_gap sp q p (by omega) (by omega)⟩
  · exact ⟨-1,.inl rfl,fun b m n p => (h ⟨b,n,p,m⟩).elim⟩

theorem middle_point (mid : recent U 4) :
    ∃ a : Int, 4 ≤ a ∧ a ≤ 6 ∧ Includes U a := by
  have pick : ∃ i : Time, U i ∧ 4 ≤ i.val ∧ i.val ≤ 6 := by
    rcases mid with x|x|x
    · exact ⟨4,x,by decide⟩
    · exact ⟨5,x,by decide⟩
    · exact ⟨6,x,by decide⟩
  obtain ⟨i,h,m,n⟩ := pick
  exact ⟨i.val,by omega,by omega,i,h,rfl⟩

theorem in_slots (tri : ∀ i : Time, T (j+i) ↔ i = 7 ∨ i = 0 ∨ i = 3)
    (adj : Pair T U) (i : Time) (h : U (j+i)) :
    (1 ≤ (i.val : Int) ∧ (i.val : Int) ≤ 2) ∨
    (4 ≤ (i.val : Int) ∧ (i.val : Int) ≤ 6) ∨
    (8 ≤ (i.val : Int) ∧ (i.val : Int) ≤ 9) := by
  have off : ¬ (i = 7 ∨ i = 0 ∨ i = 3) := fun u => adj.1 _ ((tri i).mpr u) h
  have a : i.val ≠ 7 := fun e => off (.inl (Fin.ext e))
  have b : i.val ≠ 0 := fun e => off (.inr (.inl (Fin.ext e)))
  have c : i.val ≠ 3 := fun e => off (.inr (.inr (Fin.ext e)))
  omega

theorem to_part (tri : ∀ i : Time, T (j+i) ↔ i = 7 ∨ i = 0 ∨ i = 3)
    (sp : Sparse U) (adj : Pair T U) :
    ∃ P : Part, P.Valid ∧ ∀ i : Time, U (j+i) ↔ P.site (i.val : Int) := by
  let X : Stamp := fun i => U (j+i)
  have sparse : Sparse X := sp.shift j
  have miss : ¬ recent T (j+4) := by
    rw [← shifted_recent]
    change ¬ (T (j+4) ∨ T (j+5) ∨ T (j+6))
    rw [tri,tri,tri]
    decide
  have center : recent X 4 :=
    (shifted_recent U j 4).mpr ((adj.2 _).resolve_left miss)
  obtain ⟨m,ml,mh,mid⟩ := middle_point center
  obtain ⟨u,left,ul⟩ := side_point sparse 1
  obtain ⟨v,right,vr⟩ := side_point sparse 8
  have low : u ≠ -1 → 1 ≤ u ∧ u ≤ 2 ∧ Includes X u :=
    fun h => left.resolve_left h
  have high : v ≠ -1 → 8 ≤ v ∧ v ≤ 9 ∧ Includes X v :=
    fun h => right.resolve_left h
  refine ⟨⟨u,m,v⟩,⟨ml,mh,?_,?_,?_⟩,?_⟩
  · by_cases e : u = -1
    · exact .inl e
    obtain ⟨a,b,h⟩ := low e
    exact .inr ⟨a,b,(gap_bound sparse h mid (by omega)).1⟩
  · by_cases e : v = -1
    · exact .inl e
    obtain ⟨a,b,h⟩ := high e
    exact .inr ⟨a,b,(gap_bound sparse mid h (by omega)).1⟩
  · intro eu ev
    obtain ⟨a,b,h⟩ := low eu
    obtain ⟨g,d,k⟩ := high ev
    exact (gap_bound sparse h k (by omega)).2
  · intro i
    change X i ↔ ((i.val : Int) = m ∨ (u ≠ -1 ∧ (i.val : Int) = u) ∨
      (v ≠ -1 ∧ (i.val : Int) = v))
    constructor
    · intro h
      have inc := (includes_val X i).mpr h
      rcases in_slots tri adj i h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
      · have e := ul _ inc a b
        exact .inr (.inl ⟨by omega,e⟩)
      · exact .inl (unique_in_gap sparse inc mid (by omega) (by omega))
      · have e := vr _ inc a b
        exact .inr (.inr ⟨by omega,e⟩)
    · intro h
      apply (includes_val X i).mp
      rcases h with e|⟨k,e⟩|⟨k,e⟩
      · exact e.symm ▸ mid
      · rw [e]; exact (low k).2.2
      · rw [e]; exact (high k).2.2


theorem site_clock (hp : P.Valid) {k : Int} (hk : P.site k) :
    ∃ i : Time, (i.val : Int) = k := by
  unfold Part.Valid at hp
  unfold Part.site at hk
  have bound : 0 ≤ k ∧ k < 10 := by omega
  exact ⟨⟨k.toNat,by omega⟩,Int.toNat_of_nonneg bound.1⟩

theorem cover_window (i : Time) (h : recent U i)
    (site : ∀ k : Time, U k → P.site (k.val : Int)) :
    ∃ a : Int, (i.val : Int) ≤ a ∧ a ≤ (i.val : Int) + 2 ∧ P.site (a % 10) := by
  rcases h with m|m|m
  · refine ⟨i.val,by omega,by omega,?_⟩
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    exact site _ m
  · refine ⟨(i.val : Int) + 1,by omega,by omega,?_⟩
    have e : ((i.val : Int) + 1) % 10 = ((i+1 : Time).val : Int) := by
      change _ = (((i.val + 1) % 10 : Nat) : Int)
      omega
    rw [e]
    exact site _ m
  · refine ⟨(i.val : Int) + 2,by omega,by omega,?_⟩
    have e : ((i.val : Int) + 2) % 10 = ((i+2 : Time).val : Int) := by
      change _ = (((i.val + 2) % 10 : Nat) : Int)
      omega
    rw [e]
    exact site _ m

theorem to_local (hp : P.Valid)
    (hu : ∀ i : Time, U (j+i) ↔ P.site (i.val : Int))
    (hv : ∀ i : Time, V (j+i) ↔ Q.site (i.val : Int)) (adj : Pair U V) :
    TenLocal.Apart P Q ∧ TenLocal.Cover P Q := by
  constructor
  · intro k a b
    obtain ⟨i,rfl⟩ := site_clock hp a
    exact adj.1 _ ((hu i).mpr a) ((hv i).mpr b)
  · intro k low high
    let i : Time := ⟨k.toNat,by omega⟩
    have eq : (i.val : Int) = k := Int.toNat_of_nonneg low
    rw [← eq]
    rcases adj.2 (j+i) with a|b
    · obtain ⟨z,m,n,h⟩ := cover_window i ((shifted_recent U j i).mpr a)
        (P := P) (fun v p => (hu v).mp p)
      exact ⟨z,m,n,.inl h⟩
    · obtain ⟨z,m,n,h⟩ := cover_window i ((shifted_recent V j i).mpr b)
        (P := Q) (fun v p => (hv v).mp p)
      exact ⟨z,m,n,.inr h⟩

end Xinghan.Ten
