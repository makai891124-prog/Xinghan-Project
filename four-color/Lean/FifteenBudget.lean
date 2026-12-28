import FifteenPicker

/-!
给出实际圆点数的界。选总代价最小的标记时，先最小化圆点总数，
同分才比较双点边数。补标记和取负是两个不同操作。
-/

namespace Xinghan.Marked
open Q
variable {E : Type} {s : List E} {fs : List (Star E)} {n : Nat}

def mass : List E → (E → P) → Nat
  | [], _ => 0
  | x::xs, d => dots (d x) + mass xs d

theorem cost_range (L : Nat) (i : P) : L * dots i ≤ cost L i ∧ cost L i ≤ L * dots i + 1 := by
  cases i <;> simp [dots,cost,Nat.mul_two]

theorem energy_range (L : Nat) (s : List E) (d : E → P) :
    L * mass s d ≤ energy L s d ∧ energy L s d ≤ L * mass s d + s.length := by
  induction s with
  | nil => simp [mass,energy]
  | cons x s ih =>
    have t := cost_range L (d x)
    rw [mass,energy,Nat.mul_add,List.length_cons]; omega

theorem mass_zero (s : List E) : mass s bare = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih => rw [mass,ih]; rfl

theorem mass_mod (s : List E) (d : E → P) : mass s d % 3 = dots (charge s d) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [mass,charge,Nat.add_mod,ih]
    cases d x <;> cases charge s d <;> rfl

theorem mass_pair (s : List E) (d : E → P) :
    mass s d + mass s (fun e => -d e) ≤ 3 * s.length := by
  induction s with
  | nil => simp [mass]
  | cons x s ih =>
    rw [mass,mass,List.length_cons]
    cases d x <;> simp only [show -P.z = .z from rfl,show -P.a = .b from rfl,
      show -P.b = .a from rfl,dots] <;> omega

def other (d : E → P) := fun e => -d e + P.a

theorem mass_other {d : E → P} (t : Thin s d) :
    mass s d + mass s (other d) = s.length := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have h := ih (fun _ k => t _ (List.mem_cons_of_mem _ k))
    have g : dots (d x) + dots (other d x) = 1 := by
      unfold other
      cases u : d x
      · rfl
      · rfl
      exact False.elim (t x List.mem_cons_self u)
    rw [mass,mass,List.length_cons]; omega

theorem charge_perm (d : E → P) {l t : List E} (p : l.Perm t) : charge l d = charge t d := by
  induction p with
  | nil => rfl
  | cons x h ih => rw [charge,charge,ih]
  | swap x y l => rw [charge,charge,charge,charge,← assocp,addp (d y),assocp]
  | trans _ _ ih j => exact ih.trans j

theorem charge_append (l t : List E) (d : E → P) : charge (l++t) d = charge l d + charge t d := by
  induction l with
  | nil => simp [charge]
  | cons x l ih => rw [List.cons_append,charge,charge,ih,assocp]

theorem all_charge {c : E → P} (p : Proper fs c) : charge (edges fs) c = .z := by
  induction fs with
  | nil => rfl
  | cons v fs ih =>
    obtain ⟨q,h⟩ := (proper_cons _ _ _).mp p
    have u := ((pass_split ..).mp q).1
    rcases v with ⟨x,y,z⟩
    rw [edges,charge,charge,charge,ih h,zp,← assocp]
    exact u

theorem all_weight (s : List E) (c : E → P) :
    weight s (fun _ => .a) c = exp (charge s c) := by
  induction s with
  | nil => rfl
  | cons x s ih => rw [weight,charge,atimes,ih,exp_add]

variable [DecidableEq E]

theorem names_pair (m : Paired fs) : (edges fs).Perm (names fs ++ names fs) := by
  obtain ⟨l,h,p⟩ := m
  have eq : l.Perm (names fs) := by
    apply (List.perm_ext_iff_of_nodup h (names_nodup fs)).mpr
    intro a
    rw [names,mem_dedup,p.mem_iff,List.mem_append,or_self]
  exact p.trans (eq.append eq)

theorem paired_charge (m : Paired fs) {c : E → P} (p : Proper fs c) :
    charge (names fs) c = .z := by
  have h := all_charge p
  rw [charge_perm _ (names_pair m),charge_append,pp] at h
  rw [← nn (charge (names fs) c),h]; rfl

theorem score_neg (fs : List (Star E)) (d : E → P) : score fs (fun x => -d x) = score fs d :=
  Z_reflect _ (names_nodup fs) _ (names_cover fs) d

theorem score_other (m : Paired fs) (d : E → P) : score fs (other d) = score fs d := by
  rw [← score_neg fs d]
  unfold score other
  rw [Z_join _ (names_nodup fs) fs (fun e => -d e) (fun _ => .a),Z,
      ← read_weight _ (names_nodup fs) (test fs) (fun e => -d e)]
  congr 1
  apply test_ext
  intro c p
  rw [all_weight,paired_charge m p,exp_zero,mul1]

def Cheapest (fs : List (Star E)) (d : E → P) :=
  score fs d = 1 ∧ ∀ r, score fs r ≠ 0 → mass (names fs) d ≤ mass (names fs) r

theorem cheapest_thin (a : NoLoop fs) (m : Paired fs) (b : NoBridge fs) (u : NoTheta fs)
    {r : E → P} (h : score fs r ≠ 0) :
    ∃ d, Cheapest fs d ∧ Thin (names fs) d ∧ 2 * mass (names fs) d ≤ (names fs).length ∧
      mass (names fs) d % 3 = 0 := by
  let s := names fs
  let L := s.length + 1
  obtain ⟨d,k⟩ := minimize L h
  have t := low_thin a m b u k
  have j : ∀ w, score fs w ≠ 0 → mass s d ≤ mass s w := by
    intro w e
    have hi := Nat.le_trans (Nat.le_trans (energy_range L s d).1 (k.2 w e)) (energy_range L s w).2
    apply Classical.byContradiction
    intro z
    have l := Nat.mul_le_mul_left L (show mass s w + 1 ≤ mass s d by omega)
    rw [Nat.mul_add,Nat.mul_one] at l
    omega
  refine ⟨d,⟨(bit_ne (Z_bit _ (names_nodup fs) _ (names_cover fs) d)).mp k.1,j⟩,t,?_,?_⟩
  · have h' := j (other d) (by rw [score_other m]; exact k.1)
    have e := mass_other t
    dsimp [s] at h'
    omega
  rw [mass_mod,charge_law _ (names_nodup fs) _ (names_cover fs) d k.1]; rfl

theorem mass_bump (s : List E) (hs : s.Nodup) {x : E} (m : x ∈ s) (i : P) (d : E → P) :
    mass s (bump x i d) ≤ mass s d + dots i := by
  induction s with
  | nil => simp at m
  | cons y s ih =>
    obtain ⟨a,h⟩ := List.nodup_cons.mp hs
    rcases List.mem_cons.mp m with rfl|g
    · have eq (l : List E) (u : x ∉ l) : mass l (bump x i d) = mass l d := by
        induction l with
        | nil => rfl
        | cons z l j =>
          simp only [List.mem_cons,not_or] at u
          rw [mass,mass,bump_off (Ne.symm u.1),j u.2]
      rw [mass,mass,bump_at,eq s a]
      have u : dots (d x + i) ≤ dots (d x) + dots i := by cases d x <;> cases i <;> decide
      omega
    rw [mass,mass,bump_off (fun e : y = x => a (e.symm ▸ g))]
    have u := ih h g; omega

theorem mass_tilt (s : List E) (hs : s.Nodup) {v : Star E} (m : onStar s v)
    (i : P) (d : E → P) : mass s (tilt v i d) ≤ mass s d + 3 * tick i := by
  have a := mass_bump s hs m.1 i d
  have b := mass_bump s hs m.2.1 (-i) (bump v.1 i d)
  have g : dots i + dots (-i) = 3 * tick i := by cases i <;> rfl
  unfold tilt
  omega

theorem mass_ink (s : List E) (hs : s.Nodup) (hc : Covers s fs)
    {vs : Sites E n} (o : onGraph fs vs) (d : Spec n) :
    mass s (ink vs d) ≤ 3 * active d := by
  induction vs with
  | nil => cases d; rw [ink,mass_zero]; exact Nat.zero_le _
  | cons v vs ih =>
    cases d with
    | cons i d =>
      have h := mass_tilt s hs (hc v o.1) i (ink vs d)
      have u := ih o.2 d
      rw [ink,active]
      omega

/-- From the top monomial to a binary marking at most three times as heavy as the
    minimum number of active turn coordinates. It may use different edges. -/
theorem top_budget (a : NoLoop fs) (m : Paired fs) (b : NoBridge fs) (u : NoTheta fs)
    {v : Star E} (hv : v ∈ fs) {vs : Sites E n} (o : onGraph fs vs) {x : Cube n}
    (t : Top (chart (names fs) fs v vs) x) :
    ∃ d, Cheapest fs d ∧ Thin (names fs) d ∧ 2 * mass (names fs) d ≤ (names fs).length ∧
      mass (names fs) d % 3 = 0 ∧ mass (names fs) d ≤ 3 * (omitted x + 1) := by
  let r := tilt v .a (ink vs (complement x))
  have h : score fs r ≠ 0 := by
    rw [score,show r = tilt v .a (ink vs (complement x)) from rfl,
      (optimal_probe _ (names_nodup fs) (names_cover fs) _ hv _ o t).1]
    exact one_nz
  obtain ⟨d,f,k,l,q⟩ := cheapest_thin a m b u h
  refine ⟨d,f,k,l,q,Nat.le_trans (f.2 r h) ?_⟩
  have i := mass_ink _ (names_nodup fs) (names_cover fs) o (complement x)
  have j := mass_tilt _ (names_nodup fs) (names_cover fs v hv) .a (ink vs (complement x))
  rw [complement_size] at i
  rw [show tick .a = 1 from rfl] at j
  unfold r; omega

end Xinghan.Marked
