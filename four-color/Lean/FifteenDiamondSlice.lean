import FifteenBranchFast
import FifteenTwigOrder

/-!
把一组边先读完，其他边仍可取任意值。分段收缩等于整段收缩。
这个通用操作也适用于同一条边重复出现的表。
-/
namespace Xinghan.Marked.Diamond

open Q

variable {E : Type} [DecidableEq E] {s t : List E} {d c b : E → P} {f g : Row E}

def mix (s : List E) (u c : E → P) : E → P :=
  fun x => if x ∈ s then u x else c x

def part (s : List E) (f : Row E) (d : E → P) : Row E :=
  fun c => read s (fun u => f (mix s u c)) d

theorem mix_cons (x : E) (s : List E) (i : P) (a c : E → P) :
    mix (x::s) (put x i a) c = put x i (mix s a c) := by
  funext y
  by_cases h : y=x
  · subst y; simp [mix]
  simp [mix,put,h]

theorem mix_back (s : List E) (c b : E → P) :
    mix s (mask s b) c = mix s b c := by
  funext y; by_cases m : y∈s <;> simp [mix,mask,m]

theorem part_nil (f : Row E) (d : E → P) : part [] f d = f := by
  funext c
  simp only [part,read,show mix [] bare c = c by funext y; simp [mix]]

theorem part_cons (x : E) (s : List E) (f : Row E) (d c : E → P) :
    part (x::s) f d c = step (d x)
      (part s (fun y => f (put x .z y)) d c)
      (part s (fun y => f (put x .a y)) d c)
      (part s (fun y => f (put x .b y)) d c) := by
  simp only [part,read,mix_cons]

theorem read_step (t : List E) (d : E → P) (r u v : Row E) (i : P) :
    read t (fun c => step i (r c) (u c) (v c)) d =
    step i (read t r d) (read t u d) (read t v d) := by
  simp only [step,read_add,read_scale]

theorem decompose (s t : List E) (f : Row E) (d : E → P) :
    read (s++t) f d = read t (part s f d) d := by
  induction s generalizing f with
  | nil => rw [part_nil,List.nil_append]
  | cons x s ih =>
    have r : part (x::s) f d = fun c => step (d x)
        (part s (fun y => f (put x .z y)) d c)
        (part s (fun y => f (put x .a y)) d c)
        (part s (fun y => f (put x .b y)) d c) := funext (part_cons x s f d)
    rw [List.cons_append,read,r,read_step,ih,ih,ih]

theorem nested (s t : List E) (f : Row E) (d : E → P) :
    part (s++t) f d = part t (part s f d) d := by
  funext c
  have eq : ∀ a b, mix (s++t) (mix s a b) c = mix s a (mix t b c) := by
    intro a b
    funext y
    by_cases u : y ∈ s <;> by_cases v : y ∈ t <;> simp [u,v,mix]
  unfold part
  rw [decompose]
  apply congrArg (fun t' => read t t' d)
  funext u
  simp only [part,eq]

theorem pull (s : List E) (f g : Row E) (d c : E → P)
    (o : ∀ b, f (mix s b c) = f c) :
    part s (fun b => f b * g b) d c = f c * part s g d c := by
  simp only [part,o,read_scale]

end Xinghan.Marked.Diamond
