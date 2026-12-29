import FifteenRibbonBalance

/-!
不需要参考着色的数据。只在每个组的代表位置放一个点。在匹配边上依次选择读数非零的支路，其余边保持不动。
-/
namespace Xinghan.Marked.Ribbon

open Q Needle Compass

variable {E : Type} {fs : List (Star E)} {M L T s : List E}
variable {x y z u v : E} {b c d : E → P}
variable [DecidableEq E]

def seed (L : List E) (e : E) : P := if e∈L then .a else .z

omit [DecidableEq E] in
theorem dark (s : List E) {f : E → P} (h : ∀ x ∈ s, f x=.z) : charge s f=.z := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [charge,h x List.mem_cons_self,pz]
    exact ih fun _ a => h _ (List.mem_cons_of_mem _ a)

omit [DecidableEq E] in
theorem one_term (hs : s.Nodup) (hx : x∈s) {f : E → P}
    (h : ∀ y∈s, y≠x → f y=.z) : charge s f=f x := by
  induction s with
  | nil => simp at hx
  | cons y s ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp hs
    rcases List.mem_cons.mp hx with rfl|u
    · rw [charge,dark s (fun t i => h _ (List.mem_cons_of_mem _ i)
        (fun e => a (e ▸ i))),zp]
    rw [charge,h _ List.mem_cons_self (fun t => a (t.symm ▸ u)),pz]
    exact ih b u fun t i => h _ (List.mem_cons_of_mem _ i)

theorem seed_sum (a : Roots fs M L) (u : x∈L) : net fs M x (seed L)=.a := by
  rw [net,one_term (names_nodup fs) (a.actual x u).1,sign_root,seed,ite_eq_left u,timesa]
  intro y _ h
  by_cases t : y∈L
  · have e : ¬Group fs M x y := fun w => h (a.apart x u y t w).symm
    rw [sign_off e,timesz]
  rw [seed,ite_eq_right t,ztimes]

theorem exact_seed (m : Matching fs M) (a : Roots fs M L) :
    Needle.pool (score fs) M (seed L)=1 ↔ Even fs M := by
  rw [criterion m a]
  exact ⟨And.left,fun h => ⟨h,fun x u => by rw [seed_sum a u];decide⟩⟩

def construct (fs : List (Star E)) (M L : List E) :=
  Needle.choose (score fs) M (seed L)

theorem outside (fs : List (Star E)) (M L : List E) (e : E) (t : e∉M) :
    construct fs M L e=seed L e :=
  choose_outside _ _ _ _ t

theorem solve (m : Matching fs M) (a : Roots fs M L) (u : Even fs M) :
    score fs (construct fs M L)=1 ∧
    (∀ e, e∉M → construct fs M L e=if e∈L then .a else .z) := by
  have f := (exact_seed m a).mpr u
  have t := choose_ok (score fs) M (seed L) (by rw [f];exact one_nz)
  exact ⟨(bit_ne (Z_bit _ (names_nodup fs) _ (names_cover fs) _)).mp t,outside fs M L⟩

end Xinghan.Marked.Ribbon
