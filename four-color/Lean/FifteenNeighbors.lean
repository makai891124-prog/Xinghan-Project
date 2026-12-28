import FifteenCapacity

/-!
把同一面上任意两条边都分开的二值读数。先在北端两圈内
把三角形的关系积分到九个面。再对任意多圈构造四位偶读数。
这里的构造暂不要求读数来自放点。
-/

namespace Xinghan.Marked.Belt

abbrev Node := Nat × Nat
abbrev EdgeCode := Nat → Nat → Nat

def side (x y : Nat) : List Node := [(x,y),(y,x)]
def patch := (List.range 4).flatMap fun i =>
  let j := (i+1)%4
  side 8 i ++ side i j ++ side i (4+i) ++ side j (4+i) ++ side (4+i) (4+j)

def around (i j : Nat) := (i,j) ∈ patch
instance (i j : Nat) : Decidable (around i j) := by unfold around; infer_instance

/-- These are exactly the three triangles over each sector, with edge parity
    solved for the outside edge. No condition from the far cap is used. -/
structure Cap (w : EdgeCode) (b : Nat) : Prop where
  bd : ∀ i j, around i j → w i j < 2^b
  flip : ∀ i j, around i j → w i j = w j i
  roof : ∀ i, i < 4 → w i ((i+1)%4) = w 8 i ^^^ w 8 ((i+1)%4)
  slope : ∀ i, i < 4 → w ((i+1)%4) (4+i) = w i ((i+1)%4) ^^^ w i (4+i)
  foot : ∀ i, i < 4 → w (4+i) (4+((i+1)%4)) =
    w ((i+1)%4) (4+i) ^^^ w ((i+1)%4) (4+((i+1)%4))

def focus (w : EdgeCode) (i : Nat) : Nat :=
  if i < 4 then w 8 i else if i < 8 then w 8 (i-4) ^^^ w (i-4) i else 0

theorem top (w : EdgeCode) {i : Nat} (m : i < 4) : focus w i = w 8 i := ite_eq_left m

theorem below (w : EdgeCode) {i : Nat} (m : i < 4) :
    focus w (4+i) = w 8 i ^^^ w i (4+i) := by
  simp only [focus,ite_eq_right (show ¬4+i < 4 by omega),ite_eq_left (show 4+i < 8 by omega),
    show 4+i-4 = i by omega]

theorem cap_contains (i : Nat) (m : i < 4) : around 8 i ∧ around i (4+i) := by
  have t : ∀ p ∈ List.range 4, around 8 p ∧ around p (4+p) := by decide
  exact t _ (List.mem_range.mpr m)

theorem focus_upto {w : EdgeCode} {b : Nat} (h : Cap w b) (i : Nat) :
    focus w i < 2^b := by
  by_cases m : i < 4
  · rw [top w m]
    exact h.bd _ _ (cap_contains _ m).1
  by_cases k : i < 8
  · have z := cap_contains (i-4) (by omega)
    rw [show 4+(i-4) = i by omega] at z
    rw [focus,ite_eq_right m,ite_eq_left k]
    exact Nat.xor_lt_two_pow (h.bd _ _ z.1) (h.bd _ _ z.2)
  rw [focus,ite_eq_right m,ite_eq_right k]
  exact Nat.two_pow_pos _

theorem cancel (x y z : Nat) :
    (x ^^^ y) ^^^ (y ^^^ z) = x ^^^ z := by
  rw [← Nat.xor_assoc,Nat.xor_assoc x y y,Nat.xor_self,Nat.xor_zero]

theorem difference {w : EdgeCode} {b : Nat} (h : Cap w b) {x y : Nat}
    (m : around x y) : w x y = focus w x ^^^ focus w y := by
  have symm (i j : Nat) (v : (x,y) ∈ side i j)
      (a : w i j = focus w i ^^^ focus w j) : w x y = focus w x ^^^ focus w y := by
    simp only [side,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at v
    rcases v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact a
    rw [h.flip _ _ m,Nat.xor_comm]; exact a
  obtain ⟨i,mi,r⟩ := List.mem_flatMap.mp m
  have u := List.mem_range.mp mi
  let j := (i+1)%4
  have z : j < 4 := Nat.mod_lt _ (by decide)
  have d : w j (4+i) = focus w j ^^^ focus w (4+i) := by
    rw [h.slope i u,h.roof i u,top w z,below w u,Nat.xor_comm (w 8 i),Nat.xor_assoc]
  simp only [List.mem_append] at r
  rcases r with (((r|r)|r)|r)|r
  · apply symm _ _ r
    rw [show focus w 8 = 0 from rfl,Nat.zero_xor,top w u]
  · apply symm _ _ r
    rw [top w u,top w z,h.roof i u]
  · apply symm _ _ r
    rw [top w u,below w u,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  · exact symm _ _ r d
  apply symm _ _ r
  rw [h.foot i u,d,top w z,below w z,Nat.xor_comm (w 8 j) (focus w (4+i)),Nat.xor_assoc]

theorem common_face {i j : Nat} (a : i < 9) (b : j < 9) (n : i ≠ j) :
    ∃ k, around k i ∧ around k j := by
  have shape : ∀ x ∈ List.range 9, ∀ y ∈ List.range 9, x ≠ y →
      ∃ z ∈ List.range 9, around z x ∧ around z y := by decide
  obtain ⟨k,_,rest⟩ := shape i (List.mem_range.mpr a) j (List.mem_range.mpr b) n
  exact ⟨k,rest⟩

theorem four_required {w : EdgeCode} {b : Nat} (h : Cap w b)
    (separates : ∀ k i j, around k i → around k j → i ≠ j → w k i ≠ w k j) :
    4 ≤ b := by
  have v : 9 ≤ 2^b := by
    apply bits_bound (focus w) (fun i _ => focus_upto h i)
    intro i u j d e
    by_cases r : i = j
    · exact r
    obtain ⟨k,a,c⟩ := common_face u d r
    exact False.elim (separates k i j a c r (by rw [difference h a,difference h c,e]))
  by_cases m : b ≤ 3
  · have small : 2^b ≤ 8 := Nat.pow_le_pow_right (by decide) m
    omega
  omega

/-- Layers 1 to k have four positions. Layers 0 and k+1 are the poles. -/
def onBand (k : Nat) (x : Node) :=
  x.1 ≤ k+1 ∧ x.2 < 4 ∧ (x.1 = 0 ∨ x.1 = k+1 → x.2 = 0)

def near (x y : Node) := x.1 ≤ y.1+1 ∧ y.1 ≤ x.1+1
def number (k : Nat) (x : Node) : Nat :=
  if x.1 = 0 ∨ x.1 = k+1 then 0 else 4*(1+x.1%3)+x.2
def line (k : Nat) (x y : Node) := number k x ^^^ number k y

theorem fits_four {k : Nat} {x y : Node} (a : onBand k x) (b : onBand k y) :
    line k x y < 2^4 := by
  apply Nat.xor_lt_two_pow
  · simp only [number]; split <;> simp only [onBand] at a <;> omega
  · simp only [number]; split <;> simp only [onBand] at b <;> omega

theorem even_triangle (k : Nat) (x y z : Node) :
    (line k x y ^^^ line k y z) ^^^ line k z x = 0 := by
  rw [line,line,line,cancel,Nat.xor_comm (number k z),Nat.xor_self]

theorem separates_all {k : Nat} (h : 2 ≤ k) {x y z : Node} (a : onBand k x)
    (d : onBand k y) (e : near z x) (f : near z y) (n : x ≠ y) :
    line k z x ≠ line k z y := by
  intro bad
  have eq := congrArg (fun v => number k z ^^^ v) bad
  simp only [line,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at eq
  apply n
  simp only [onBand,near] at a d e f
  apply Prod.ext <;> simp only [number] at eq <;> split at eq <;> split at eq <;> omega

end Xinghan.Marked.Belt
