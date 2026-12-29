import FifteenMirrorPrice

/-!
每个位置只登记进来的环边与此处的虚线。下一处的入边就是此处的出边。所有重复的虚线名字在原图、各条环和各次读数中都查同一个函数。
-/
namespace Xinghan.Marked.Mirror

open Q
variable {E : Type} {B : List (List (E × E))} {A : List (E × E)}
variable {f g h : E → P} {i j k : P} {e m t : E} {M : List E}

def rim (A : List (E × E)) := A.map Prod.fst
def pins (A : List (E × E)) := A.map Prod.snd
def letters (f : E → P) (A : List (E × E)) := (pins A).map f

def atFront {T : Type} (fn : E → T) (last : T) : List (E × E) → T
  | [] => last
  | (x,_)::_ => fn x

def path (f : E → P) (last : P) : List (E × E) → Prop
  | [] => True
  | (x,r)::as => turn (f r) (f x)=some (atFront f last as) ∧ path f last as

def line (last : E) : List (E × E) → List (Star E)
  | [] => []
  | (x,r)::as => (x,r,atFront id last as)::line last as

def loop : List (E × E) → List (Star E)
  | [] => []
  | (x,r)::as => line x ((x,r)::as)

def web (B : List (List (E × E))) := B.flatMap loop
def ribs (B : List (List (E × E))) := B.flatMap rim
def wires (B : List (List (E × E))) := B.flatMap pins

def apart (L M : List E) : Prop := ∀ e∈L, e∉M

def Layout (B : List (List (E × E))) := (ribs B).Nodup ∧ apart (ribs B) (wires B)

def Agree (g f : E → P) (M : List E) : Prop := ∀ x∈M, g x=f x

def Safe (f : E → P) (B : List (List (E × E))) :=
  ∀ A ∈ B, Returns (letters f A)

theorem front_apply (A : List (E × E)) (f : E → P) (t : E) :
    f (atFront id t A)=atFront f (f t) A := by cases A <;> rfl

theorem line_at (A : List (E × E)) (f : E → P) (t : E) :
    Proper (line t A) f ↔ path f (f t) A := by
  induction A with
  | nil => simp [line,Proper,path]
  | cons v A ih =>
    obtain ⟨e,m⟩ := v
    rw [line,proper_cons,ih,path,turn_add]
    simp only [passes,front_apply,add_eq_dark]

theorem path_front (u : path f j A) :
    run (letters f A) (atFront f j A)=some j := by
  induction A with
  | nil => rfl
  | cons v A ih =>
    obtain ⟨e,m⟩ := v
    exact made.mpr ⟨_,u.1,ih u.2⟩

theorem round_ok (h : Proper (loop A) f) : Returns (letters f A) := by
  cases A with
  | nil => exact ⟨.z,rfl⟩
  | cons v A =>
    obtain ⟨e,m⟩ := v
    exact ⟨f e,path_front ((line_at ((e,m)::A) f e).mp h)⟩

theorem from_web (h : Proper (web B) f) : Safe f B := by
  intro A a
  exact round_ok (fun v hv => h v (List.mem_flatMap.mpr ⟨A,a,hv⟩))

theorem same_rim (a : Agree g f (pins A)) : letters g A=letters f A :=
  List.map_congr_left a

theorem loop_by (a : Agree g f (pins A)) (p : Proper (loop A) g) :
    Returns (letters f A) := by
  rw [←same_rim a]
  exact round_ok p

theorem preserve (a : Agree g f (wires B)) (p : Proper (web B) g) : Safe f B := by
  intro A h
  rw [←same_rim (show Agree g f (pins A) from
    fun x e => a _ (List.mem_flatMap.mpr ⟨A,h,e⟩))]
  exact from_web p A h

end Xinghan.Marked.Mirror
