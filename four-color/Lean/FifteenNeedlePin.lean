import FifteenWindow

/-!
固定一组边的指数为零，也就是把这些边的非零域值都定为一。
若再读一条边便没有歧义，固定后一份可行记录给出的无点读数为一。
-/
namespace Xinghan.Marked.Needle

open Q

variable {E : Type} {fs : List (Star E)} {x : E} {M : List E} {b c : E → P}

theorem proper_map (t : P → P) (h : ∀ i j, t i = t j → i = j) (p : Proper fs b) :
    Proper fs (fun e => t (b e)) := by
  intro v m
  have z := (sum_zero_iff ..).mp (p v m)
  exact (sum_zero_iff ..).mpr ⟨fun k => z.1 (h _ _ k),
    fun k => z.2.1 (h _ _ k), fun k => z.2.2 (h _ _ k)⟩

theorem invert (p : Proper fs b) : Proper fs (fun e => -b e) :=
  proper_map (fun i => -i) (by intro i j; cases i <;> cases j <;> decide) p

def blank (M : List E) (c : E → P) := ∀ e ∈ M, c e = .z

def keep (fs : List (Star E)) (M : List E) := inspect M bare (test fs)

theorem kept (fs : List (Star E)) (M : List E) (c : E → P) :
    keep fs M c ≠ 0 ↔ Proper fs c ∧ blank M c := by
  constructor
  · intro t
    obtain ⟨r,g⟩ := inspect_nz M bare (test fs) c t
    exact ⟨(test_live fs c).2 r,g⟩
  rintro ⟨p,q⟩
  rw [keep,inspect_at M bare (test fs) c q,test_ok _ _ p]
  exact one_nz


theorem filter_at (M : List E) (x : E) (b c : E → P) (f : Row E)
    (h : blank M b) : inspect (x::M) b f c =
      if c x = b x then inspect M bare f c else 0 := by
  by_cases t : blank M c
  · rw [inspect,inspect_at M b _ c (fun e k => (t e k).trans (h e k).symm),
        inspect_at M bare _ c t]
  have a : inspect (x::M) b f c = 0 := by
    apply Classical.byContradiction
    intro ne
    have g := (inspect_nz _ _ _ _ ne).2
    exact t (fun e k => (g e (List.mem_cons_of_mem _ k)).trans (h e k))
  have d : inspect M bare f c = 0 := Classical.byContradiction
    fun ne => t (inspect_nz _ _ _ _ ne).2
  simp [a,d]

def off (fs : List (Star E)) (M : List E) (x : E) :=
  ∀ c, Proper fs c → blank M c → c x ≠ .z

theorem split_weight (p : Proper fs b) (h : blank M b) (r : off fs M x) :
    (fun c => exp (P.a * c x) * keep fs M c) =
    fun c => exp (b x) * inspect (x::M) b (test fs) c +
      exp (-b x) * inspect (x::M) (fun e => -b e) (test fs) c := by
  have g : blank M (fun e => -b e) := by
    intro e m
    simp [h e m,show -P.z = .z from rfl]
  funext c
  rw [filter_at _ _ _ _ _ h,filter_at _ _ _ _ _ g,atimes]
  change _ = exp (b x) * (if c x = b x then keep fs M c else 0) +
    exp (-b x) * (if c x = -b x then keep fs M c else 0)
  by_cases t : keep fs M c = 0
  · simp [t]
  obtain ⟨u,v⟩ := (kept ..).mp t
  have f := r c u v
  have a := r b p h
  cases hx : b x <;> cases hy : c x <;> simp [hx,hy,show -P.a = .b from rfl,show -P.b = .a from rfl] at f a ⊢


variable [DecidableEq E]

def partialRead (fs : List (Star E)) (M : List E) := read (names fs) (keep fs M)

def start (x : E) : E → P := bump x .a bare

theorem anchor (w : ∀ e ∈ x::M, e ∈ names fs) (m : Pins fs (x::M))
    (p : Proper fs b) (h : blank M b) (r : off fs M x) :
    partialRead fs M (start x) = 1 := by
  rw [partialRead,start,← read_shift _ (names_nodup fs) x (w x List.mem_cons_self),
    split_weight p h r,read_add,read_scale,read_scale,pin_read w m p,
    pin_read w m (invert p)]
  have k := r b p h
  change exp (b x) * 1 + exp (-b x) * 1 = 1
  cases h : b x with
  | z => exact False.elim (k h)
  | a | b => rfl

end Xinghan.Marked.Needle
