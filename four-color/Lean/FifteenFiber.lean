import FifteenSpectral

/-!
把同一条转向记录背后的所有实现放在一起。以其中任一份为中心做反射，
其余实现严格两两配对。这里不要求图连通，也不假定只有三份实现。
-/

namespace Xinghan.Marked
open Q

variable {E : Type} {n : Nat}

def centered (s : List E) (b c k : E → P) :=
  ∀ x ∈ s, -(b x + c x) = k x

theorem center_symm {s : List E} {b c k : E → P} (h : centered s b c k) : centered s b k c := by
  intro x hx
  rw [← h x hx,invp,nn]
  generalize b x = i
  generalize c x = j
  cases i <;> cases j <;> rfl

theorem center_put [DecidableEq E] {s : List E} {x : E} (hx : x ∉ s) {b c k : E → P}
    (h : centered s b c k) {i j : P} (eq : -(b x + i) = j) :
    centered (x::s) b (put x i c) (put x j k) := by
  intro y hy
  rcases List.mem_cons.mp hy with e|m
  · subst y; rw [put_at,put_at,eq]
  have t : y ≠ x := fun e => hx (e ▸ m)
  rw [put_off t,put_off t,h y m]

theorem perm_step (i : P) (f g : P → Q) (eq : ∀ j, f j = g (-(i+j))) :
    f .z + f .a + f .b = g .z + g .a + g .b := by
  rw [eq,eq,eq]
  cases i with
  | z => exact (assocQ _ _ _).trans ((congrArg (fun u => g .z + u)
      (plusQ (g .b) (g .a))).trans (assocQ _ _ _).symm)
  | a =>
    change g .b + g .a + g .z = _
    rw [plusQ (g .b),plusQ (_+_),assocQ]
  | b =>
    change g .a + g .z + g .b = _
    rw [plusQ (g .a)]

theorem fixed_step (i : P) (f : P → Q) (eq : ∀ j, f j = f (-(i+j))) :
    f .z + f .a + f .b = f i := by
  cases i with
  | z => rw [assocQ,show f .a = f .b from eq .a,doubleQ,add0]
  | a => rw [plusQ (f .z) (f .a),assocQ,show f .z = f .b from eq .z,doubleQ,add0]
  | b => rw [show f .z = f .a from eq .z,doubleQ,zero_add]

theorem paired_sum [DecidableEq E] (s : List E) (hs : s.Nodup) (b : E → P)
    (f g : Row E) (h : ∀ c k, centered s b c k → f c = g k) :
    read s f bare = read s g bare := by
  induction s generalizing f g with
  | nil => exact h bare bare (by simp [centered])
  | cons x s ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hs
    rw [read,read,show bare x = .z from rfl,step_zero,step_zero]
    exact perm_step (b x) (fun i => read s (fun c => f (put x i c)) bare)
        (fun i => read s (fun c => g (put x i c)) bare)
        (fun i => ih ht _ _ fun c k a => h _ _ (center_put hn a rfl))

theorem odd_sum [DecidableEq E] (s : List E) (hs : s.Nodup) (b : E → P)
    (f : Row E) (h : ∀ c k, centered s b c k → f c = f k) :
    read s f bare = f (mask s b) := by
  induction s generalizing f with
  | nil =>
    rw [read,show mask [] b = bare by funext x; simp [mask,bare]]
  | cons x s ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hs
    rw [read,show bare x = .z from rfl,step_zero,mask_cons]
    have eq (i : P) : read s (fun c => f (put x i c)) bare =
        read s (fun c => f (put x (-(b x+i)) c)) bare :=
      paired_sum s ht b _ _ fun c k a => h _ _ (center_put hn a rfl)
    rw [fixed_step (b x) (fun i => read s (fun c => f (put x i c)) bare) eq]
    exact ih ht _ fun c k a => h _ _ (center_put hn a (by rw [pp,nn]))

def observes : {n : Nat} → Sites E n → ((Star E) → Prop) → Prop
  | _, .nil, _ => True
  | _, .cons v vs, p => p v ∧ observes vs p

def lock : {n : Nat} → Sites E n → (E → P) → Row E → Row E
  | _, .nil, _, f => f
  | _, .cons v vs, b, f => lock vs b (cap v (turn v b) f)

theorem lock_add (vs : Sites E n) (b : E → P) (f g : Row E) :
    lock vs b (fun u => f u + g u) = fun c => lock vs b f c + lock vs b g c := by
  induction vs generalizing f g with
  | nil => rfl
  | cons v vs ih =>
    have t : cap v (turn v b) (fun u => f u + g u) =
        fun c => cap v (turn v b) f c + cap v (turn v b) g c := by
      funext c; unfold cap; split <;> simp
    rw [lock,t,ih]; rfl

theorem lock_value (vs : Sites E n) (b : E → P) (f : Row E) (c : E → P) :
    lock vs b f c ≠ 0 ↔ f c ≠ 0 ∧ observes vs (fun v => turn v c = turn v b) := by
  induction vs generalizing f with
  | nil => simp [lock,observes]
  | cons v vs ih =>
    rw [lock,ih,observes]
    by_cases h : turn v c = turn v b <;> simp [cap,h]

theorem lock_live {fs : List (Star E)} (vs : Sites E n) (b : E → P)
    {f : Row E} (h : liveAt fs f) : liveAt fs (lock vs b f) := by
  induction vs generalizing f with
  | nil => exact h
  | cons v vs ih => exact ih (cap_live h _ _)

theorem turns_choice {v : Star E} {b : E → P} (h : passes v b) :
    turn v b = .a ∨ turn v b = .b := by
  have u := turn_nz _ _ h
  cases e : turn v b with
  | z => exact False.elim (u e)
  | a => exact .inl rfl
  | b => exact .inr rfl

theorem cap_neg {fs : List (Star E)} {f : Row E} (h : liveAt fs f)
    {v : Star E} (hv : v ∈ fs) :
    cap v .b f = fun c => f c + cap v .a f c := by
  funext c
  by_cases t : f c = 0
  · simp [cap,t]
  rcases turns_choice ((h c).2 t v hv) with u|u <;> simp [cap,u]

theorem zero_lock [DecidableEq E] (s : List E) (hs : s.Nodup) {fs : List (Star E)}
    (hc : Covers s fs) (vs : Sites E n) (o : onGraph fs vs) (b : E → P) (p : Proper fs b)
    {f : Row E} (h : liveAt fs f) (e : ∀ x, mono vs (read s f) x ≠ true) :
    read s (lock vs b f) bare = 0 := by
  induction vs generalizing f with
  | nil =>
    have u := bit_decoded _ (read_bit_base s f fun c => (h c).1)
    rw [lock,← u]
    have t := e .nil
    rw [mono] at t
    rw [show decide (read s f bare = 1) = false from Bool.eq_false_iff.mpr t]; rfl
  | cons v vs ih =>
    obtain ⟨hv,ho⟩ := o
    have low (x : Cube _) := e (.cons false x)
    simp only [mono,Bool.false_eq_true,↓reduceIte,select_read s hs v (hc v hv)] at low
    have l := ih ho (cap_live h v .a) low
    have r := ih ho h (fun x => e (.cons true x))
    rw [lock]
    rcases turns_choice (p v hv) with t|t
    · rw [t]; exact l
    rw [t,cap_neg h hv,lock_add,read_add,l,r,add0]

/-- A linear condition, independent of whether any legal state exists. -/
def Determines (fs : List (Star E)) (vs : Sites E n) :=
  ∀ c, (∀ v ∈ fs, total v c = .z) → observes vs (fun v => turn v c = .z) →
    ∀ v ∈ fs, turn v c = .z

def selectAll : (fs : List (Star E)) → Sites E fs.length
  | [] => .nil
  | v::fs => .cons v (selectAll fs)

theorem observe_all (fs : List (Star E)) (q : Star E → Prop) :
    observes (selectAll fs) q ↔ ∀ v ∈ fs, q v := by
  induction fs with
  | nil => simp [selectAll,observes]
  | cons v fs ih => simp [selectAll,observes,ih]

theorem all_determine (fs : List (Star E)) : Determines fs (selectAll fs) :=
  fun _ _ t => (observe_all _ _).mp t

theorem all_in (fs gs : List (Star E)) (h : ∀ v ∈ gs, v ∈ fs) : onGraph fs (selectAll gs) := by
  induction gs with
  | nil => trivial
  | cons v gs ih => exact ⟨h _ List.mem_cons_self,ih fun w m => h _ (List.mem_cons_of_mem _ m)⟩

theorem observe_map {vs : Sites E n} {q r : Star E → Prop} (h : observes vs q)
    (p : ∀ v, q v → r v) : observes vs r := by
  induction vs with
  | nil => trivial
  | cons v vs ih => exact ⟨p _ h.1,ih h.2⟩

theorem observe_mem {fs : List (Star E)} {vs : Sites E n} {q : Star E → Prop}
    (h : onGraph fs vs) (p : ∀ v ∈ fs, q v) : observes vs q := by
  induction vs with
  | nil => trivial
  | cons v vs ih => exact ⟨p _ h.1,ih h.2⟩

theorem total_sub (v : Star E) (b c : E → P) :
    total v (fun x => c x + -b x) = total v c + -total v b := by
  rw [total,total,total,invp,invp,twist (c v.1),twist (_+_) (_ + _)]

theorem turn_sub (v : Star E) (b c : E → P) :
    turn v (fun x => c x + -b x) = turn v c + -turn v b := by
  rw [turn,turn,turn,invp,invp,twist]

theorem pass_split (v : Star E) (c : E → P) :
    passes v c ↔ total v c = .z ∧ turn v c ≠ .z := by
  rw [passes,sum_zero_iff,split_iff,total,turn,ne_eq,ne_eq,cancelp]

theorem same_turns {fs : List (Star E)} {vs : Sites E n} (h : Determines fs vs)
    {b c : E → P} (p : Proper fs b) (r : Proper fs c)
    (t : observes vs (fun v => turn v c = turn v b)) :
    ∀ v ∈ fs, turn v c = turn v b := by
  let m := fun x => c x + -b x
  have q : ∀ v ∈ fs, total v m = .z := by
    intro v hv
    dsimp [m]
    rw [total_sub,
      ((pass_split _ _).mp (r v hv)).1,((pass_split _ _).mp (p v hv)).1,pn]
  have u : observes vs (fun v => turn v m = .z) :=
    observe_map t (by intro v g; dsimp [m]; rw [turn_sub,g,pn])
  intro v hv
  have k := h m q u v hv
  dsimp [m] at k
  rwa [turn_sub,cancelp] at k

end Xinghan.Marked
