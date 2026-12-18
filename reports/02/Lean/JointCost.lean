import Std

/-!
A process is an exact finite bag of records. Work on one old-reading fibre.
No probabilities, metrics, fixed sample order, or independence hypotheses.
-/
namespace JointCost
variable {X : Type}
abbrev Test (X : Type) := X → Bool

def answer (qs : List (Test X)) (x : X) := qs.map (fun q => q x)

def rows (qs : List (Test X)) (xs : List X) := xs.map (answer qs)

def hit (qs : List (Test X)) (xs : List X) : Nat :=
  xs.countP (fun x => qs.all (fun q => q x))

def gap (qs : List (Test X)) (xs ys : List X) : Int :=
  (hit qs xs : Int) - (hit qs ys : Int)

/-- An inclusion-minimal nonzero conjunction. The list order only indexes tests. -/
structure Minimal (qs : List (Test X)) (xs ys : List X) : Prop where
  diff : gap qs xs ys ≠ 0
  below : ∀ t : List (Test X), t.Sublist qs → t.length < qs.length → gap t xs ys = 0

theorem nil_hit (xs : List X) : hit [] xs = xs.length := by
  simp [hit,List.countP_eq_length_filter]

theorem yes_hit (q : Test X) (qs : List (Test X)) (xs : List X) :
    hit (q::qs) xs = hit qs (xs.filter q) := by
  simp only [hit,List.countP_eq_length_filter,List.filter_filter,List.all_cons]
  simp [Bool.and_comm]

theorem split_hit (q : Test X) (qs : List (Test X)) (xs : List X) :
    hit qs (xs.filter q) + hit qs (xs.filter fun x => !q x) = hit qs xs := by
  have h := List.Perm.filter (fun x => qs.all (fun a => a x)) (List.filter_append_perm q xs)
  simpa only [hit,List.countP_eq_length_filter,List.filter_append,List.length_append]
    using h.length_eq

theorem yes_gap (q : Test X) (qs : List (Test X)) (xs ys : List X) :
    gap qs (xs.filter q) (ys.filter q) = gap (q::qs) xs ys := by
  simp only [gap,yes_hit]

theorem no_gap (q : Test X) (qs : List (Test X)) (xs ys : List X) :
    gap qs (xs.filter fun x => !q x) (ys.filter fun x => !q x) =
    gap qs xs ys - gap (q::qs) xs ys := by
  have a := split_hit q qs xs
  have b := split_hit q qs ys
  simp only [gap,yes_hit]
  omega

theorem branch {q : Test X} {qs : List (Test X)} {xs ys : List X}
    (h : Minimal (q::qs) xs ys) :
    Minimal qs (xs.filter q) (ys.filter q) ∧
    Minimal qs (xs.filter fun x => !q x) (ys.filter fun x => !q x) ∧
    gap qs (xs.filter fun x => !q x) (ys.filter fun x => !q x) =
      -gap (q::qs) xs ys := by
  have lift (t : List (Test X)) (sub : t.Sublist qs) (lt : t.length < qs.length) :
      gap (q::t) xs ys = 0 := h.below _ (sub.cons_cons q) (by simp [lt])
  have drop (t : List (Test X)) (sub : t.Sublist qs) :
      gap t xs ys = 0 := h.below _ (sub.cons q) (by have := sub.length_le; simp; omega)
  have hn : gap qs (xs.filter fun x => !q x) (ys.filter fun x => !q x) =
      -gap (q::qs) xs ys := by rw [no_gap, drop qs (.refl _), Int.zero_sub]
  refine ⟨⟨by rw [yes_gap]; exact h.diff, ?_⟩, ⟨?_,?_⟩, hn⟩
  · intro t sub lt
    rw [yes_gap, lift t sub lt]
  · rw [hn]
    have hd := h.diff
    omega
  · intro t sub lt
    rw [no_gap, drop t sub, lift t sub lt]
    rfl

/-- A nonzero contrast on d tests that vanishes on all proper sublists
    needs at least 2^d times its amplitude in total sample mass. -/
theorem volume {qs : List (Test X)} {xs ys : List X} (h : Minimal qs xs ys) :
    2 ^ qs.length * (gap qs xs ys).natAbs ≤ xs.length + ys.length := by
  induction qs generalizing xs ys with
  | nil =>
    simp [gap,nil_hit]
    omega
  | cons q qs ih =>
    obtain ⟨hp,hn,e⟩ := branch h
    have a := ih hp
    have b := ih hn
    rw [yes_gap] at a
    rw [e,Int.natAbs_neg] at b
    have c := (List.filter_append_perm q xs).length_eq
    have d := (List.filter_append_perm q ys).length_eq
    simp only [List.length_append] at c d
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
    omega

theorem size_bound {qs : List (Test X)} {xs ys : List X} (h : Minimal qs xs ys) :
    2 ^ qs.length ≤ xs.length + ys.length := by
  have hd := h.diff
  have ht : 1 ≤ (gap qs xs ys).natAbs := by omega
  exact Nat.le_trans (by simpa using Nat.mul_le_mul_left (2 ^ qs.length) ht) (volume h)

/-- Agreement of the empirical joint laws forces agreement on every sublist. -/
theorem hit_sublist {t qs : List (Test X)} (hs : t.Sublist qs) :
    ∃ f : List Bool → Bool, ∀ x, f (answer qs x) = t.all (fun q => q x) := by
  induction hs with
  | slnil => exact ⟨fun _ => true, fun _ => rfl⟩
  | cons q _ ih =>
    obtain ⟨f,h⟩ := ih
    exact ⟨fun b => f b.tail, fun x => h x⟩
  | cons_cons q _ ih =>
    obtain ⟨f,h⟩ := ih
    refine ⟨fun b => b.headD false && f b.tail,fun x => ?_⟩
    change (q x && f (answer _ x)) = _
    rw [h]
    rfl

theorem perm_implies_gap {qs : List (Test X)} {xs ys : List X}
    (h : (rows qs xs).Perm (rows qs ys)) (t : List (Test X)) (hs : t.Sublist qs) :
    gap t xs ys = 0 := by
  obtain ⟨f,hf⟩ := hit_sublist hs
  have e : (rows qs xs).countP f = (rows qs ys).countP f := by
    simpa only [List.countP_eq_length_filter] using (h.filter f).length_eq
  have eq : f ∘ answer qs = fun x => t.all (fun q => q x) := funext hf
  simp only [rows,List.countP_map,eq] at e
  simp [gap,hit,e]

theorem split_rows (q : Test X) (qs : List (Test X)) (xs : List X) :
    (rows (q::qs) xs).Perm
    ((rows qs (xs.filter q)).map (List.cons true) ++
      (rows qs (xs.filter fun x => !q x)).map (List.cons false)) := by
  have h := (List.filter_append_perm q xs).symm.map (answer (q::qs))
  unfold rows
  rw [List.map_append] at h
  refine h.trans ?_
  rw [List.map_map, List.map_map]
  apply List.Perm.append
  · apply List.Perm.of_eq
    apply List.map_congr_left
    intro x hx
    have he := (List.mem_filter.mp hx).2
    simp [answer,he]
  · apply List.Perm.of_eq
    apply List.map_congr_left
    intro x hx
    have he := (List.mem_filter.mp hx).2
    simp at he
    simp [answer,he]

/-- Binary conjunction statistics suffice for every joint cell, with repetitions. -/
theorem joint_iff (qs : List (Test X)) (xs ys : List X) :
    (rows qs xs).Perm (rows qs ys) ↔ ∀ t : List (Test X), t.Sublist qs → gap t xs ys = 0 := by
  refine ⟨perm_implies_gap,?_⟩
  induction qs generalizing xs ys with
  | nil =>
    intro h
    have e := h [] (.refl _)
    simp [gap,nil_hit] at e
    have len : xs.length = ys.length := by omega
    have z : answer ([] : List (Test X)) = fun _ => [] := rfl
    simp [rows,z, List.map_const',len]
  | cons q qs ih =>
    intro h
    have hp : (rows qs (xs.filter q)).Perm (rows qs (ys.filter q)) := by
      apply ih
      intro t sub
      rw [yes_gap,h _ (sub.cons_cons q)]
    have hn : (rows qs (xs.filter fun x => !q x)).Perm (rows qs (ys.filter fun x => !q x)) := by
      apply ih
      intro t sub
      rw [no_gap,h _ (sub.cons q),h _ (sub.cons_cons q)]
      rfl
    exact (split_rows q qs xs).trans (((hp.map _).append (hn.map _)).trans
      (split_rows q qs ys).symm)

end JointCost

namespace JointCost
variable {X : Type}

/-- Minimality stated entirely in terms of empirical joint observations. -/
theorem minimal_iff (qs : List (Test X)) (xs ys : List X) :
    Minimal qs xs ys ↔
    (¬(rows qs xs).Perm (rows qs ys)) ∧
    ∀ t : List (Test X), t.Sublist qs → t.length < qs.length →
      (rows t xs).Perm (rows t ys) := by
  constructor
  · intro h
    refine ⟨fun he => h.diff (perm_implies_gap he qs (.refl _)),?_⟩
    intro t hs ht
    apply (joint_iff _ _ _).mpr
    exact fun u hu => h.below u (hu.trans hs) (Nat.lt_of_le_of_lt hu.length_le ht)
  · rintro ⟨hne,h⟩
    have below : ∀ t : List (Test X), t.Sublist qs → t.length < qs.length → gap t xs ys = 0 :=
      fun t hs ht => perm_implies_gap (h t hs ht) t (.refl _)
    refine ⟨fun e => hne ((joint_iff _ _ _).mpr ?_), below⟩
    intro t hs
    by_cases hl : t.length < qs.length
    · exact below t hs hl
    · have he := hs.eq_of_length (by have := hs.length_le; omega)
      rw [he,e]

/-- Removing dispensable questions never increases any monotone cost. -/
theorem shrink {qs : List (Test X)} {xs ys : List X}
    (h : ¬(rows qs xs).Perm (rows qs ys)) :
    ∃ t, t.Sublist qs ∧ Minimal t xs ys := by
  classical
  by_cases m : Minimal qs xs ys
  · exact ⟨qs,.refl _,m⟩
  have ex : ∃ t : List (Test X), t.Sublist qs ∧ t.length < qs.length ∧
              ¬(rows t xs).Perm (rows t ys) := by
    apply Classical.byContradiction
    intro no
    apply m
    refine (minimal_iff _ _ _).mpr ⟨h,?_⟩
    intro t sub lt
    exact Classical.byContradiction fun he => no ⟨t,sub,lt,he⟩
  obtain ⟨t,sub,lt,hd⟩ := ex
  obtain ⟨u,su,hu⟩ := shrink hd
  exact ⟨u,su.trans sub,hu⟩
termination_by qs.length

/-- Budget equivalence: restricted menus, arbitrary downward-closed prices. -/
theorem feasible_iff (menu : List (Test X) → Prop)
    (down : ∀ {t s : List (Test X)}, t.Sublist s → menu s → menu t) (xs ys : List X) :
    (∃ qs, menu qs ∧ ¬(rows qs xs).Perm (rows qs ys)) ↔
    (∃ t, menu t ∧ gap t xs ys ≠ 0) := by
  constructor
  · rintro ⟨qs,hm,hd⟩
    obtain ⟨t,hs,ht⟩ := shrink hd
    exact ⟨t,down hs hm,ht.diff⟩
  · rintro ⟨t,hm,hd⟩
    exact ⟨t,hm,fun e => hd (perm_implies_gap e t (.refl _))⟩

/-- A separating family from Report I §18 always exposes a small witness
    for inequivalent finite bags. -/
theorem small_witness [DecidableEq X] (qs : List (Test X)) (xs ys : List X)
    (inj : Function.Injective (answer qs)) (different : ¬xs.Perm ys) :
    ∃ t : List (Test X), t.Sublist qs ∧ Minimal t xs ys ∧
      2 ^ t.length ≤ xs.length + ys.length := by
  have ne : ¬(rows qs xs).Perm (rows qs ys) := by
    intro h
    apply different
    apply List.perm_iff_count.mpr
    intro x
    have aux (zs : List X) : (rows qs zs).count (answer qs x) = zs.count x := by
      induction zs with
      | nil => rfl
      | cons z zs ih =>
        have eq : answer qs z = answer qs x ↔ z = x := ⟨fun e => inj e, congrArg _⟩
        change (answer qs z :: rows qs zs).count _ = _
        simp only [List.count_cons, ih, beq_iff_eq,eq]
    rw [←aux xs,←aux ys]
    exact h.count_eq _
  obtain ⟨t,s,m⟩ := shrink ne
  exact ⟨t,s,m,size_bound m⟩

/-- All comparisons up to a finite order suffice, irrespective of source size. -/
theorem cutoff (qs : List (Test X)) (xs ys : List X) (k : Nat)
    (size : xs.length + ys.length < 2^k)
    (low : ∀ t : List (Test X), t.Sublist qs → t.length < k → gap t xs ys = 0) :
    (rows qs xs).Perm (rows qs ys) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨t,s,m⟩ := shrink h
  apply m.diff
  apply low t s
  have hm := size_bound m
  exact Nat.lt_of_not_ge fun ge =>
    Nat.not_le_of_gt size (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ge) hm)

end JointCost

namespace Parity
open JointCost
abbrev Bits := List Bool
def first (x : Bits) : Bool := x.headD false
def later (q : Test Bits) : Test Bits := fun x => q x.tail
def coords : Nat → List (Test Bits)
  | 0 => []
  | n+1 => first :: (coords n).map later

/-- Two recursively generated bags. b indicates the desired parity. -/
def side : Nat → Bool → List Bits
  | 0, b => if b then [] else [[]]
  | n+1,b => (side n b).map (List.cons false) ++ (side n (!b)).map (List.cons true)

theorem length_coords (n : Nat) : (coords n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [coords,ih]

theorem length_side (n : Nat) (b : Bool) : (side (n+1) b).length = 2^n := by
  induction n generalizing b with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [side,List.length_append,List.length_map,List.length_map,ih,ih,Nat.pow_succ]
    omega

theorem side_parity (n : Nat) (b : Bool) (x : Bits) (hx : x ∈ side n b) :
    x.length = n ∧ x.foldr Bool.xor false = b := by
  induction n generalizing b x with
  | zero =>
    cases b <;> simp [side] at hx
    subst x; decide
  | succ n ih =>
    rw [side,List.mem_append] at hx
    rcases hx with h|h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      obtain ⟨e,f⟩ := ih b u hu
      simp [e,f]
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      obtain ⟨e,f⟩ := ih (!b) u hu
      simp [e,f]

theorem skip (qs : List (Test Bits)) (n : Nat) (b : Bool) :
    hit (qs.map later) (side (n+1) b) = hit qs (side n b) + hit qs (side n (!b)) := by
  rw [side]
  simp [hit,List.countP_append, List.countP_map,Function.comp_def,later]

theorem keep (qs : List (Test Bits)) (n : Nat) (b : Bool) :
    hit (first :: qs.map later) (side (n+1) b) = hit qs (side n (!b)) := by
  rw [side]
  simp [hit,List.countP_append, List.countP_map,Function.comp_def,later,first]

/-- Every strict sublist has the same joint multiset; the full list differs. -/
theorem sharp (n : Nat) : Minimal (coords n) (side n false) (side n true) := by
  induction n with
  | zero =>
    refine ⟨by decide,?_⟩
    intro t _ lt
    simp [coords] at lt
  | succ n ih =>
    rw [coords]
    constructor
    · have e := ih.diff
      simp only [gap,keep,Bool.not_true,Bool.not_false] at e ⊢
      omega
    · intro t sub lt
      rcases List.sublist_cons_iff.mp sub with s|⟨u,rfl,s⟩
      · obtain ⟨v,_,rfl⟩ := List.sublist_map_iff.mp s
        simp only [gap,skip,Bool.not_true,Bool.not_false]
        omega
      · obtain ⟨v,sv,rfl⟩ := List.sublist_map_iff.mp s
        simp only [List.length_map,List.length_cons] at lt
        have e := ih.below v sv (by omega)
        simp only [gap,keep,Bool.not_true,Bool.not_false] at e ⊢
        omega

theorem sharp_observed (n : Nat) :
    let l := side (n+1) false
    let r := side (n+1) true
    l.length = 2^n ∧ r.length = 2^n ∧
    ¬ (rows (coords (n+1)) l).Perm (rows (coords (n+1)) r) ∧
    ∀ t : List (Test Bits), t.Sublist (coords (n+1)) → t.length ≤ n →
      (rows t l).Perm (rows t r) := by
  obtain ⟨ne,h⟩ := (minimal_iff _ _ _).mp (sharp (n+1))
  exact ⟨length_side _ _,length_side _ _,ne,fun t sub le => h t sub (by rw [length_coords]; omega)⟩
end Parity
