import FifteenBeltField

/-!
四个固定读数区分同一面上的任意两条边。n 是加圈次数，
总圈数为 n+1。层号从南往北。允许把两层间的邻接放宽，
只保留层差至多为一，距离二的结论依然成立。
-/

namespace Xinghan.Marked.Belt

inductive Place where
  | south | north | ring (t : Nat) (j : Sector)
  deriving DecidableEq, Repr

open Place

def valid (n : Nat) : Place → Prop
  | ring t _ => t ≤ n
  | _ => True

def height (n : Nat) : Place → Nat
  | south => 0
  | north => n+2
  | ring t _ => t+1

def close (n : Nat) (x y : Place) :=
  height n x ≤ height n y+1 ∧ height n y ≤ height n x+1

def chart (n : Nat) (b : Sector) : Place → Sheet
  | south => S
  | north => center (n+1)
  | ring t j => atRing n b t j

def southBit (p : Bool) (b : Sector) :=
  decide (b.val = 3) || (decide (b.val = 0) && !p)

def tileBit (u v : Bool) (i b : Sector) := (active b && u) ^^ spot b v i

def score (n : Nat) : Place → Sector → Bool
  | south => southBit (phase n 0)
  | north => fun b => active b && odd (n+1)
  | ring t j => tileBit (odd t) (phase n t) j

theorem uses_chart {n : Nat} {x : Place} (m : valid n x) (b : Sector) :
    chart n b x ⊆ disks n := by
  cases x with
  | south => exact widen (n:=0) (l:=S) (by decide) (Nat.zero_le n)
  | north => exact center_uses (Nat.le_refl _)
  | ring t j =>
    change t ≤ n at m
    exact List.append_subset.mpr ⟨center_uses (by omega),widen (off_base ..) (Nat.zero_le _)⟩

theorem read_chart {n : Nat} {x : Place} (m : valid n x) (b : Sector) :
    ray (phase n 0) b n (chart n b x) = score n x b := by
  cases x with
  | south =>
    rw [chart,original _ _ _ (by decide)]
    have v : ∀ p : Bool, ∀ a : Sector, signal p a S = southBit p a := by decide
    exact v _ _
  | north => exact center_reads _ _ (Nat.le_refl _)
  | ring t j => exact ring_reads _ _ m

theorem south_clear {t n : Nat} {j : Sector} (m : t ≤ 1) :
    score n south ≠ score n (ring t j) := by
  intro e
  have h : ∀ a b u : Bool, ∀ i : Sector, (∀ c, southBit a c = tileBit u b i c) →
      u = false ∧ a ≠ b := by decide
  obtain ⟨p,q⟩ := h _ _ _ _ (congrFun e)
  change phase n 0 ≠ phase n t at q
  simp [odd] at p
  exact q (congrArg (phase n) (by omega))

theorem north_clear {t n : Nat} {j : Sector} (v : t ≤ n) (m : n ≤ t+1) :
    score n north ≠ score n (ring t j) := by
  intro e
  have h : ∀ a b u : Bool, ∀ i : Sector, (∀ c, (active c && a) = tileBit u b i c) →
      a = u ∧ b = true := by decide
  obtain ⟨p,q⟩ := h (odd (n+1)) (phase n t) (odd t) j (congrFun e)
  rw [Bool.eq_iff_iff] at p
  simp [odd,phase] at p q
  omega

theorem tile_injective : ∀ a b c d : Bool, ∀ i j : Sector,
    (∀ k, tileBit a b i k = tileBit c d j k) → i = j ∧ a = c ∧ b = d := by decide

theorem phase_separates {n r t : Nat} (u : r ≤ n) (v : t ≤ n)
    (x : r ≤ t+2) (y : t ≤ r+2)
    (p : odd r = odd t) (q : phase n r = phase n t) : r = t := by
  rw [Bool.eq_iff_iff] at p q
  simp [odd,phase] at p q
  omega

theorem score_local {n : Nat} {x y : Place} (u : valid n x) (v : valid n y)
    (a : height n x ≤ height n y+2) (d : height n y ≤ height n x+2)
    (h : score n x = score n y) : x = y := by
  cases x <;> cases y <;> simp only [height] at a d
  · rfl
  · have f := congrFun h 3; cases f
  · exact False.elim (south_clear (by omega) h)
  · have f := congrFun h 3; cases f
  · rfl
  · exact False.elim (north_clear v (by omega) h)
  · exact False.elim (south_clear (by omega) h.symm)
  · exact False.elim (north_clear u (by omega) h.symm)
  obtain ⟨e,p,q⟩ := tile_injective _ _ _ _ _ _ (congrFun h)
  exact congr (congrArg ring (phase_separates u v (by omega) (by omega) p q)) e

def pair (n : Nat) (b : Sector) (x y : Place) := chart n b x ++ chart n b y

theorem any_pair {n : Nat} {x y z : Place} (u : valid n x) (v : valid n y)
    (a : close n z x) (d : close n z y) (neq : x ≠ y) :
    ∃ b : Sector, score n x b ≠ score n y b := by
  apply Classical.byContradiction
  intro no
  unfold close at a d
  apply neq
  apply score_local u v (by omega) (by omega)
  exact funext fun b => Classical.byContradiction fun h => no ⟨b,h⟩

/-- A live original degree-zero closed reading, algebraic side.
    This theorem needs only the two new endpoints, no coloring. -/
theorem lights_up {n : Nat} {x y z : Place} (u : valid n x) (v : valid n y)
    (w : valid n z) (a : close n z x) (d : close n z y) (neq : x ≠ y) :
    ∃ b : Sector, LiveFilm (disks n)
      ((pair n b z x ++ pair n b z y)::bands (phase n 0) b n) blank := by
  obtain ⟨b,m⟩ := any_pair u v a d neq
  let l := pair n b z x ++ pair n b z y
  let p := phase n 0
  have sub : l ⊆ disks n :=
    List.append_subset.mpr ⟨List.append_subset.mpr ⟨uses_chart w b,uses_chart u b⟩,
      List.append_subset.mpr ⟨uses_chart w b,uses_chart v b⟩⟩
  have bright : ray p b n l = true := by
    have s (r t : Sheet) : ray p b n (r++t) = (ray p b n r ^^ ray p b n t) := hit_add ..
    unfold l pair
    rw [s,s,s,read_chart u,read_chart v]
    generalize score n x b = X at m ⊢
    generalize score n y b = Y at m ⊢
    generalize ray p b n (chart n b z) = Z
    cases X <;> cases Y <;> cases Z <;> first | rfl | contradiction
  refine ⟨b,disks_simple _,?_,?_,?_⟩
  · intro r t
    rcases List.mem_cons.mp t with rfl|t
    · exact fun _ i => sub i
    exact band_used _ _ _ _ t
  · rw [degreeZero,List.length_cons]
    have t := grade (phase n 0) b n
    omega
  apply (bit_ne (pulse_bit (disks_simple n) (band_used p b n) blank
    (l:=l) (fun _ i => sub i))).mp
  intro zero
  change (bits (pulse (disks n) (bands p b n) blank l)).1 = true at bright
  rw [zero] at bright
  cases bright

end Xinghan.Marked.Belt
