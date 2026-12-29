import FifteenMirrorFilter

/-!
把一条代表边从固定值改成一个带点标记。三种取值就是这一维的三个加数。
-/
namespace Xinghan.Marked.Mirror

open Q
variable {E : Type} {B : List (List (E × E))} {A : List (E × E)}
variable {f g h : E → P} {i j k : P} {e m t : E} {M : List E}
variable {D : List (E × Mark)}
variable {s L : List E} {ρ : Row E} {b c d : E → P}

def valAt (r : Mark) (i : P) : Q :=
  if Bin r i i then 1 else 0

def factor (r : Mark) (i : P) : Q :=
  step i (valAt r .z) (valAt r .a) (valAt r .b)

def amount (d : E → P) : List (E × Mark) → Q
  | [] => 1
  | (x,r)::D => factor r (d x) * amount d D

theorem signal_cons (x : E) (r : Mark) (D : List (E × Mark)) (b : E → P) :
    signal ((x,r)::D) b=valAt r (b x)*signal D b := by
  by_cases h : act r (b x)=some (b x)
  · have y : valAt r (b x)=1 := ite_eq_left (as_path.mpr h)
    rw [y,one_mul]
    by_cases t : accept D b
    · rw [sign_in (occupied.mpr ⟨h,t⟩),sign_in t]
    rw [sign_out (fun p => t (occupied.mp p).2),sign_out t]
  have y : valAt r (b x)=0 := ite_eq_right (fun t => h (as_path.mp t))
  rw [sign_out (fun p => h (occupied.mp p).1),y,zero_mul]

theorem step_right (i : P) (u v w k : Q) :
    step i (u*k) (v*k) (w*k)=step i u v w * k := by
  rw [prodQ u,prodQ v,prodQ w,step_scale,prodQ]

variable [DecidableEq E]

def paint (d : E → P) : List E → (E → P)
  | [] => bare
  | e::L => bump e (d e) (paint d L)

theorem unpaint (x : E) (t : x∉L) (d : E → P) : paint d L x=.z := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    simp only [List.mem_cons,not_or] at t
    rw [paint,bump_off t.1,ih t.2]

theorem painted (n : L.Nodup) (x : E) (t : x∈L) (d : E → P) :
    paint d L x=d x := by
  induction L with
  | nil => contradiction
  | cons y L ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp n
    by_cases u : x=y
    · subst y
      rw [paint,bump_at,unpaint _ a,pz]
    rw [paint,bump_off u,ih b ((List.mem_cons.mp t).resolve_left u)]

theorem growing (w : e∉M) (i : P) (ρ : Row E) (b : E → P) :
    inspect (M++[e]) (put e i b) ρ =
      fun c => if c e=i then inspect M b ρ c else 0 := by
  have a (c : E → P) : Agree c (put e i b) (M++[e]) ↔ Agree c (put e i b) (e::M) := by
    have eq (x : E) : x∈M++[e] ↔ x∈e::M := by simp [or_comm]
    simp only [Agree,eq]
  have t (c : E → P) : Agree c (put e i b) M ↔ Agree c b M := by
    have q (x : E) (hx : x∈M) := put_off (show x≠e from fun g => w (g ▸ hx)) i b
    exact ⟨fun h x y => (h x y).trans (q x y),fun h x y => (h x y).trans (q x y).symm⟩
  funext c
  rw [on_same a,filter_cons,on_same t,put_at]

theorem open_one (v : s.Nodup) (a : e∈s) (w : e∉M) (k : P) (b d : E → P) (ρ : Row E) :
    read s (inspect M b ρ) (bump e k d) =
      step k
        (read s (inspect (M++[e]) (put e .z b) ρ) d)
        (read s (inspect (M++[e]) (put e .a b) ρ) d)
        (read s (inspect (M++[e]) (put e .b b) ρ) d) := by
  rw [←read_shift s v _ a, growing w,growing w,growing w,step,
    ←read_scale,←read_scale,←read_add,←read_add]
  congr 1
  funext c
  cases c e <;> simp [exp_zero]

end Xinghan.Marked.Mirror
