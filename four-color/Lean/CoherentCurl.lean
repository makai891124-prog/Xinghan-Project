import CoherentDensity

/-!
# 四位取等时，每一方向都属于一个有向方形

用活跃取 +1，静止取 -1。各行符号和为零，故任一列与某另一列的内积为负。
再沿这两个方向作四次重排，就能在同一张二维面上读出双方的激活。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.Twin (K)
open Xinghan.CoherentTrap (Edge fire)
open Xinghan.Flux (Surface)
open Xinghan.SignCube (sum_scale sum_swap sum_add)

section
variable {I X : Type} {L : List I} {F : (I → Bool) → I → Bool} {i j : I}
  {xs : List (I → Bool)} {s : I → Bool}

noncomputable def spin (F : (I → Bool) → I → Bool) (s : I → Bool) (i : I) : Int :=
  if s i ≠ F s i then 1 else -1

theorem spin_total (L : List I) (F : (I → Bool) → I → Bool) (s : I → Bool) :
    (L.map (spin F s)).sum =
      2 * (Sieve.count L (fun i => s i ≠ F s i) : Int) - (L.length : Int) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,BitFiber.count_push,List.length_cons,ih]
    unfold spin
    by_cases h : s i ≠ F s i <;> simp [h] <;> omega

theorem spin_neg (h : F (toggleAt i s) i = F s i) :
    spin F (toggleAt i s) i = -spin F s i := by
  unfold spin
  rw [h,show toggleAt i s i = !s i from ReturnOrder.set_at _ _ _]
  cases s i <;> cases F s i <;> decide

theorem toggle_comm (ne : j ≠ i) (s : I → Bool) :
    toggleAt j (toggleAt i s) = toggleAt i (toggleAt j s) := by
  funext k
  by_cases e : k = i
  · subst k
    simp [toggleAt,ReturnOrder.set,Ne.symm ne]
  by_cases h : k = j
  · subst k
    simp [toggleAt,ReturnOrder.set,ne]
  · simp [toggleAt,ReturnOrder.set,e,h]

theorem curl_nonnegative {ys : List X} {f : X → Int} (h : ∀ x ∈ ys, 0 ≤ f x) :
    0 ≤ (ys.map f).sum ∧ ((ys.map f).sum = 0 → ∀ x ∈ ys, f x = 0) := by
  induction ys with
  | nil => simp
  | cons x ys ih =>
    obtain ⟨lo,eq⟩ := ih (fun z m => h z (List.mem_cons_of_mem _ m))
    have first := h x List.mem_cons_self
    rw [List.map_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro sum y my
    rcases List.mem_cons.mp my with rfl|my
    · omega
    · exact eq (by omega) y my

theorem spin_inner (mi : i ∈ L) (init : ∃ s, s ∈ xs)
    (zero : ∀ s ∈ xs, (L.map (spin F s)).sum = 0) :
    ∃ j ∈ L, j ≠ i ∧ (xs.map (fun s => spin F s i * spin F s j)).sum < 0 := by
  let p := fun k : I => fun s : I → Bool => spin F s i * spin F s k
  let g := fun k => (xs.map (p k)).sum
  have sum : (L.map g).sum = 0 := by
    unfold g
    rw [sum_swap L xs p]
    apply SignCube.sum_zero
    intro s ms
    change (L.map (fun k => spin F s i * spin F s k)).sum = 0
    rw [sum_scale,zero s ms,Int.mul_zero]
  have square (s : I → Bool) : p i s = 1 := by
    unfold p spin
    split <;> decide
  obtain ⟨s,ms⟩ := init
  have diag : 0 ≤ g i ∧ g i ≠ 0 := by
    obtain ⟨lo,eq⟩ := curl_nonnegative (ys := xs) (f := p i) (fun t _ => by rw [square]; decide)
    exact ⟨lo,fun h => by have z := eq h s ms; rw [square] at z; contradiction⟩
  apply byContradiction
  intro no
  have nonneg (k) (m : k ∈ L) : 0 ≤ g k := by
    by_cases e : k = i
    · exact e.symm ▸ diag.1
    · exact Int.le_of_not_gt (fun lt => no ⟨k,m,e,lt⟩)
  exact diag.2 ((curl_nonnegative nonneg).2 sum _ mi)

theorem toggle_sum (nd : xs.Nodup) (closed : ∀ s ∈ xs, toggleAt i s ∈ xs)
    (g : (I → Bool) → Int) : (xs.map (fun s => g (toggleAt i s))).sum = (xs.map g).sum := by
  have inj : Function.Injective (toggleAt i) :=
    fun {x y} e => (toggle_inverse i x).symm.trans
      ((congrArg (toggleAt i) e).trans (toggle_inverse i y))
  have nt : (xs.map (toggleAt i)).Nodup :=
    List.pairwise_map.mpr (nd.imp fun ne eq => ne (inj eq))
  have perm : (xs.map (toggleAt i)).Perm xs := by
    apply (List.perm_ext_iff_of_nodup nt nd).mpr
    intro t
    rw [List.mem_map]
    exact ⟨fun ⟨s,m,e⟩ => e ▸ closed _ m,
      fun h => ⟨_,closed t h,toggle_inverse _ _⟩⟩
  simpa only [List.map_map,Function.comp_def] using Ten.perm_sum (perm.map g)

theorem curl_face (nd : xs.Nodup) (ci : ∀ s ∈ xs, toggleAt i s ∈ xs)
    (cj : ∀ s ∈ xs, toggleAt j s ∈ xs) (g : (I → Bool) → Int)
    (neg : (xs.map g).sum < 0) :
    ∃ s ∈ xs, g s + g (toggleAt i s) + g (toggleAt j s) +
      g (toggleAt j (toggleAt i s)) < 0 := by
  apply byContradiction
  intro no
  let f := fun s => g s + g (toggleAt i s) + g (toggleAt j s) + g (toggleAt j (toggleAt i s))
  have lo : 0 ≤ (xs.map f).sum :=
    (curl_nonnegative (f := f) (ys := xs)
      (fun s m => Int.le_of_not_gt (fun lt => no ⟨s,m,lt⟩))).1
  unfold f at lo
  rw [sum_add,sum_add,sum_add,toggle_sum nd ci g,toggle_sum nd cj g,
    toggle_sum nd ci (fun s => g (toggleAt j s)),toggle_sum nd cj g] at lo
  omega

theorem curl_algebra (a b d e : Int) (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (hd : d = 1 ∨ d = -1) (he : e = 1 ∨ e = -1)
    (neg : a * b + (-a) * e + d * (-b) + (-d) * (-e) < 0) :
    (a = 1 ∧ b = -1 ∧ e = 1 ∧ d = -1) ∨
    (a = -1 ∧ b = 1 ∧ e = -1 ∧ d = 1) := by
  have h : (a - d) * (b - e) < 0 := by
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub]
    rw [Int.neg_mul,Int.mul_neg,Int.neg_mul_neg] at neg
    omega
  by_cases lt : a - d < 0
  · have pos : 0 < b - e := by
      apply byContradiction
      intro bad
      have zero := Int.mul_nonneg (show 0 ≤ -(a - d) by omega) (show 0 ≤ -(b - e) by omega)
      rw [Int.neg_mul_neg] at zero
      omega
    omega
  · have ne : b - e < 0 := by
      apply byContradiction
      intro bad
      have zero := Int.mul_nonneg (show 0 ≤ a - d by omega) (show 0 ≤ b - e by omega)
      omega
    have pos : 0 < a - d := by
      by_cases z : a - d = 0
      · rw [z,Int.zero_mul] at h; omega
      · omega
    omega

theorem spin_pos (p : spin F s i = 1) : s i ≠ F s i := by
  apply byContradiction
  intro h
  simp [spin,h] at p

theorem spin_off (p : spin F s i = -1) : s i = F s i := by
  apply byContradiction
  intro h
  simp [spin,h] at p

theorem spin_curl (ne : j ≠ i) (ms : s ∈ xs)
    (cj : ∀ s ∈ xs, toggleAt j s ∈ xs)
    (ri : ∀ s ∈ xs, spin F (toggleAt i s) i = -spin F s i)
    (rj : ∀ s ∈ xs, spin F (toggleAt j s) j = -spin F s j)
    (ci : ∀ s ∈ xs, toggleAt i s ∈ xs)
    (neg : let g := fun t => spin F t i * spin F t j
           g s + g (toggleAt i s) + g (toggleAt j s) + g (toggleAt j (toggleAt i s)) < 0) :
    ∃ t ∈ xs, t i ≠ F t i ∧ t j = F t j ∧ (toggleAt i t) j ≠ F (toggleAt i t) j ∧
      (toggleAt j t) i = F (toggleAt j t) i := by
  have pm (t) (k) : spin F t k = 1 ∨ spin F t k = -1 := by unfold spin; split <;> simp
  have ei : spin F (toggleAt j (toggleAt i s)) i = -spin F (toggleAt j s) i := by
    rw [toggle_comm ne,ri _ (cj s ms)]
  have ej := rj _ (ci s ms)
  dsimp only at neg
  rw [ri s ms,rj s ms,ei,ej] at neg
  rcases curl_algebra _ _ _ _ (pm _ _) (pm _ _) (pm _ _) (pm _ _) neg with
    ⟨a,b,e,d⟩|⟨a,b,e,d⟩
  · exact ⟨s,ms,spin_pos a,spin_off b,spin_pos e,spin_off d⟩
  · refine ⟨toggleAt j s,cj _ ms,spin_pos d,spin_off ?_,spin_pos ?_,spin_off ?_⟩
    · rw [rj s ms,b]
    · rw [← toggle_comm ne,ej,e]
      decide
    · rw [toggle_inverse,a]
end


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {fs : List (Ten.Face V)}
  {T : Bits G v x l c → Prop}

theorem Setup.square_curl (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (square : ∀ i ∈ P.bc, P.square fs i)
    (init : ∃ s, T s) (live : ∀ s, T s → P.live s)
    (closed : ∀ s, T s → ∀ i ∈ P.bc, T (fire P.out s i))
    (no : ∀ i ∈ P.bc, ∀ b, ¬ Edge P.bc P.out T i b i (!b))
    (four : P.bc.length = 4) {i : K G v x l c} (mi : i ∈ P.bc) :
    ∃ j ∈ P.bc, j ≠ i ∧ ∃ s, T s ∧ s i ≠ P.out s i ∧ s j = P.out s j ∧
      (toggleAt i s) j ≠ P.out (toggleAt i s) j ∧ (toggleAt j s) i = P.out (toggleAt j s) i := by
  let xs := Sieve.restrictTo (Fixed.switchCube P.keys) T
  have nd : xs.Nodup := (Fixed.cube_nodup P.key_nd).filter _
  have table (s) : s ∈ xs ↔ T s := by
    unfold xs
    rw [Clauses.mem_restrict]
    exact ⟨And.right,fun h => ⟨Fixed.cube_total P.key_mem s,h⟩⟩
  have sat := (P.square_density surface square init live closed no).2 four
  have zero (s) (m : s ∈ xs) : (P.bc.map (spin P.out s)).sum = 0 := by
    rw [spin_total,(sat _ ((table _).mp m)).1,four]
    decide
  have turn (k) (mk : k ∈ P.bc) (s) (m : s ∈ xs) : toggleAt k s ∈ xs :=
    (table _).mpr (((sat _ ((table _).mp m)).2 _ mk).2.1)
  have rev (k) (mk : k ∈ P.bc) (s) (m : s ∈ xs) :
      spin P.out (toggleAt k s) k = -spin P.out s k :=
    spin_neg (((sat _ ((table _).mp m)).2 _ mk).2.2)
  obtain ⟨s,ts⟩ := init
  obtain ⟨j,mj,ne,neg⟩ := spin_inner mi ⟨s,(table _).mpr ts⟩ zero
  obtain ⟨u,mu,h⟩ := curl_face nd (turn i mi) (turn j mj) _ neg
  obtain ⟨t,mt,shape⟩ := spin_curl ne mu (turn j mj) (rev i mi) (rev j mj) (turn i mi) h
  exact ⟨j,mj,ne,t,(table t).mp mt,shape⟩

end Xinghan.Joint
