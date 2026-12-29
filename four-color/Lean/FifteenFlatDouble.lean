import FifteenFlatLoops

/-!
固定一串点，先看各球面组是否满足这串点。再加两个同位点恰好筛选一个厚位。借用几何次数以下恒等为零，可切回所有低阶矩。
-/
namespace Xinghan.Marked.Flat

open Sector
variable {ι : Type}

abbrev Reader (α ι : Type) := α → List ι → Bool
variable {α : Type}

def repeatTwo : List ι → List ι
  | [] => []
  | e::l => e::e::repeatTwo l

theorem twice_length (l : List ι) : (repeatTwo l).length=2*l.length := by
  induction l <;> simp_all [repeatTwo] <;> omega

def paired (f : Reader α ι) (photo : α → Mask ι) :=
  ∀ x e q, f x (e::e::q)=(photo x e && f x q)

def inside (s : List α) (f : Reader α ι) (photo : α → Mask ι) (q : List ι) :=
  (s.filter fun x => f x q).map photo

def read (s : List α) (f : Reader α ι) (q : List ι) := parity (fun x => f x q) s

variable {f : Reader α ι} {photo : α → Mask ι}

theorem extra (h : paired f photo) (x : α) (p q : List ι) :
    f x (repeatTwo p++q)=(f x q && test p (photo x)) := by
  induction p with
  | nil => simp [repeatTwo,test]
  | cons i p ih =>
    rw [repeatTwo,List.cons_append,List.cons_append,h,ih]
    simp [test,Bool.and_left_comm]

theorem parity_map {β : Type} (s : List α) (g : α → β) (p : β → Bool) :
    parity p (s.map g)=parity (fun x => p (g x)) s := by
  induction s <;> simp_all [parity]

theorem snapshot (s : List α) (h : paired f photo) (p q : List ι) :
    read s f (repeatTwo p++q) = moment (inside s f photo q) p := by
  unfold read moment inside
  rw [parity_map,select]
  exact same _ _ _ fun x _ => extra h _ _ _

/-- Lower degrees vanish by homogeneity, including after restricting positions. -/
def lower_zero (s : List α) (f : Reader α ι) (d : Nat) :=
  ∀ q, q.length<d → read s f q=false

def pad_dark (s : List α) (f : Reader α ι) (q : List ι) (k : Nat) :=
  ∀ p, p.length=k → read s f (repeatTwo p++q)=false

theorem all_levels {s : List α} {q : List ι} {k} (h : paired f photo)
    (a : lower_zero s f (q.length+2*k)) :
    pad_dark s f q k ↔ dark (inside s f photo q) k := by
  constructor
  · intro b p m
    rw [← snapshot _ h]
    rcases Nat.eq_or_lt_of_le m with r|r
    · exact b p r
    exact a _ (by rw [List.length_append,twice_length];omega)
  intro b p m;rw [snapshot _ h];exact b p (Nat.le_of_eq m)


variable {s : List α} {q : List ι} {k : Nat}

theorem paired_lower (h : paired f photo) (a : lower_zero s f (q.length+2*k))
    (t : (inside s f photo q).Nodup) (n : inside s f photo q≠[])
    (b : pad_dark s f q k) : 2^(k+1)≤(inside s f photo q).length :=
  lower t ((all_levels h a).mp b) n

theorem paired_rigid (h : paired f photo) (a : lower_zero s f (q.length+2*k))
    (t : (inside s f photo q).Nodup) (n : (inside s f photo q).length=2^(k+1)) :
    pad_dark s f q k ↔ affine (inside s f photo q) :=
  (all_levels h a).trans (equality_case t n)

theorem escape (h : paired f photo) (a : lower_zero s f (q.length+2*k))
    (t : (inside s f photo q).Nodup) (n : inside s f photo q≠[])
    (b : (inside s f photo q).length<2^(k+1)) :
    ∃ p : List ι, p.length=k ∧ read s f (repeatTwo p++q)=true := by
  apply Classical.byContradiction
  intro l
  exact Nat.not_lt.mpr (paired_lower h a t n
    (fun p r => Bool.eq_false_iff.mpr fun e => l ⟨p,r,e⟩)) b

theorem minimum (h : paired f photo) (a : lower_zero s f (q.length+2*k))
    (t : (inside s f photo q).Nodup) (n : inside s f photo q≠[]) :
    2^k≤(inside s f photo q).length := by
  cases k with
  | zero =>
    have e : (inside s f photo q).length≠0 := fun v => n (List.eq_nil_of_length_eq_zero v)
    simp;omega
  | succ k =>
    have e : dark (inside s f photo q) k := by
      intro p u
      rw [← snapshot _ h];apply a
      rw [List.length_append,twice_length];omega
    exact lower t e n


/- A component read toggles a bit involutively, or kills the packet. -/
variable {κ : Type}

def covered (m : Move ι α κ) (x : α) (e : ι) := (m e x).isSome
def toggle_law (m : Move ι α κ) :=
  ∀ e x f, m e x=some f → ∀ t, f (f t)=t

theorem same_pair [DecidableEq κ] {m : Move ι α κ}
    (h : toggle_law m) (z : κ) (target : α → κ) :
    paired (fun x l => checkOne m z x l (target x)) (covered m) := by
  intro x e q
  cases a : m e x with
  | none => simp [covered,checkOne,a]
  | some f =>
    have t := h e x f a (target x)
    simp [covered,checkOne,a,t]

end Xinghan.Marked.Flat
