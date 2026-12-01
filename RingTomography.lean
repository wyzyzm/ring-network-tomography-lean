import Std

/-! 相邻两链路探针的环形网络层析。整数表示指定单位的对数损耗。
    双倍坐标避免除法取整，允许无噪声网格外的半格估计。 -/
namespace RingTomography

def encode (anchor cur : Int) : List Int → List Int
  | [] => [cur + anchor]
  | b :: bs => (cur + b) :: encode anchor b bs

def alt : List Int → Int
  | [] => 0
  | y :: ys => y - alt ys

/-- 每条边输出更新之前的坐标；最后的闭环坐标不再重复输出。 -/
def walk (seed : Int) : List Int → List Int
  | [] => []
  | y :: ys => seed :: walk (y-seed) ys

def decode2 (ys : List Int) : List Int :=
  walk (alt ys) (ys.map (fun y => 2*y))

def flipTail (d : Int) : List Int → List Int
  | [] => []
  | x :: xs => (x+d) :: flipTail (-d) xs

theorem alt_encode (anchor cur : Int) (xs : List Int) :
    alt (encode anchor cur xs) =
      if xs.length % 2 = 0 then cur + anchor else cur - anchor := by
  induction xs generalizing cur with
  | nil => simp [encode, alt]
  | cons b bs ih =>
    simp only [encode, alt, ih, List.length_cons]
    split <;> split <;> omega

theorem walk_encode (anchor cur : Int) (xs : List Int) :
    walk cur (encode anchor cur xs) = cur :: xs := by
  induction xs generalizing cur with
  | nil => rfl
  | cons b bs ih =>
    simp only [encode, walk]
    have h : cur + b - cur = b := by omega
    rw [h, ih]

theorem double_encode (anchor cur : Int) (xs : List Int) :
    (encode anchor cur xs).map (fun y => 2*y) =
    encode (2*anchor) (2*cur) (xs.map (fun y => 2*y)) := by
  induction xs generalizing cur with
  | nil => simp [encode, Int.mul_add]
  | cons b bs ih => simp [encode, Int.mul_add, ih]

/-- xs 是除起点外的链路；其长度为偶数时，环的总长度为奇数。 -/
theorem decode2_odd (a : Int) (xs : List Int) (h : xs.length % 2 = 0) :
    decode2 (encode a a xs) = (a :: xs).map (fun x => 2*x) := by
  simp only [decode2, alt_encode, if_pos h, double_encode, List.map_cons]
  have ha : a + a = 2*a := by omega
  rw [ha, walk_encode]

theorem odd_unique (a b : Int) (xs ys : List Int)
    (hx : xs.length % 2 = 0) (hy : ys.length % 2 = 0)
    (obs : encode a a xs = encode b b ys) : a :: xs = b :: ys := by
  have h := congrArg decode2 obs
  rw [decode2_odd _ _ hx, decode2_odd _ _ hy] at h
  have aux (u v : List Int) (hh : u.map (fun x => 2*x) = v.map (fun x => 2*x)) :
      u = v := by
    induction u generalizing v with
    | nil => cases v <;> simp_all
    | cons z zs ih =>
      cases v with
      | nil => simp at hh
      | cons t ts =>
        simp only [List.map_cons, List.cons.injEq] at hh
        obtain ⟨he, ht⟩ := hh
        have e : z = t := by omega
        rw [e, ih ts ht]
  exact aux _ _ h

/-- 开链传播核：不同种子带来交替正负的偏移。 -/
theorem encode_shift (anchor cur d : Int) (xs : List Int) :
    encode (if xs.length % 2 = 0 then anchor-d else anchor+d)
      (cur+d) (flipTail (-d) xs) = encode anchor cur xs := by
  induction xs generalizing cur d with
  | nil =>
    change [cur + d + (anchor-d)] = [cur + anchor]
    congr 1 <;> omega
  | cons b bs ih =>
    simp only [List.length_cons, flipTail, encode]
    have h1 : cur + d + (b + -d) = cur + b := by omega
    rw [h1]
    have h2 : (if (bs.length + 1) % 2 = 0 then anchor - d else anchor + d) =
        (if bs.length % 2 = 0 then anchor - (-d) else anchor + (-d)) := by
      split <;> split <;> omega
    rw [h2, ih b (-d)]

/-- 偶数环：参数整体交替偏移后，可观测数据完全相同。 -/
theorem even_ambiguous (a d : Int) (xs : List Int)
    (h : xs.length % 2 = 1) (hd : d ≠ 0) :
    encode (a+d) (a+d) (flipTail (-d) xs) = encode a a xs ∧
    (a+d) :: flipTail (-d) xs ≠ a :: xs := by
  constructor
  · simpa [h] using encode_shift a a d xs
  · intro he
    have hf := (List.cons.inj he).1
    omega

/-- 每个读数可以有不同的带符号误差，统一半宽为 e。 -/
inductive Near (e : Int) : List Int → List Int → Prop where
  | nil : Near e [] []
  | cons {a b : Int} {xs ys : List Int}
      (lo : -e ≤ a-b) (hi : a-b ≤ e) (tail : Near e xs ys) :
      Near e (a :: xs) (b :: ys)

theorem alt_stability {e : Int} {xs ys : List Int} (h : Near e xs ys) :
    -(xs.length : Int)*e ≤ alt xs - alt ys ∧
     alt xs - alt ys ≤ (xs.length : Int)*e := by
  induction h with
  | nil => simp [alt]
  | @cons a b xs ys lo hi tail ih =>
    simp only [List.length_cons, Int.natCast_succ, alt]
    simp only [Int.neg_mul, Int.add_mul, Int.one_mul] at *
    omega

/-- 奇数环上任意指定起点的双倍估计误差至多 n e。 -/
theorem odd_noise_bound {e a : Int} {xs obs : List Int}
    (odd : xs.length % 2 = 0) (h : Near e obs (encode a a xs)) :
    -(obs.length : Int)*e ≤ alt obs - 2*a ∧
     alt obs - 2*a ≤ (obs.length : Int)*e := by
  have b := alt_stability h
  rw [alt_encode, if_pos odd] at b
  constructor <;> omega

/-- 交替噪声达到三角不等式上界。 -/
def adversary (e : Int) : List Int → List Int
  | [] => []
  | a :: xs => (a+e) :: adversary (-e) xs

theorem adversary_near (e : Int) (xs : List Int) :
    ∀ s : Int, (-e ≤ s ∧ s ≤ e) → Near e (adversary s xs) xs := by
  induction xs with
  | nil => intro s hs; exact .nil
  | cons a xs ih =>
    intro s hs
    apply Near.cons
    · omega
    · omega
    · exact ih (-s) (by constructor <;> omega)

theorem adversary_exact (e : Int) (xs : List Int) :
    alt (adversary e xs) - alt xs = (xs.length : Int)*e := by
  induction xs generalizing e with
  | nil => simp [adversary, alt]
  | cons a xs ih =>
    have b := ih (-e)
    rw [Int.mul_neg] at b
    simp only [adversary, alt, List.length_cons, Int.natCast_succ]
    rw [Int.add_mul, Int.one_mul]
    omega


/-- 任意环只要一个已校准的起始链路就能唯一重建，偶环也适用。 -/
theorem calibrated_unique (a : Int) (xs ys : List Int)
    (h : encode a a xs = encode a a ys) : xs = ys := by
  have r := congrArg (walk a) h
  rw [walk_encode, walk_encode] at r
  exact (List.cons.inj r).2

theorem encode_length (anchor cur : Int) (xs : List Int) :
    (encode anchor cur xs).length = xs.length + 1 := by
  induction xs generalizing cur with
  | nil => rfl
  | cons b bs ih => simp [encode, ih]

/-- 界可取等：对给定真值构造合法误差并给出双倍起点误差的等式。 -/
theorem odd_bound_attained (a e : Int) (xs : List Int)
    (ho : xs.length % 2 = 0) (he : 0 ≤ e) :
    ∃ obs, Near e obs (encode a a xs) ∧
      alt obs - 2*a = ((xs.length+1 : Nat) : Int)*e := by
  let raw := encode a a xs
  refine ⟨adversary e raw, adversary_near e raw e (by constructor <;> omega), ?_⟩
  have r := adversary_exact e raw
  dsimp [raw] at r ⊢
  rw [encode_length, alt_encode, if_pos ho] at r
  omega


/-- 未读后缀提供 alt，已读前缀提供 p 或 q；挪动分界不增加总误差预算。 -/
theorem walk_stability {e : Int} {xs ys : List Int} (hn : Near e xs ys)
    (p q b : Int) (hb : -b ≤ p-q ∧ p-q ≤ b) :
    Near (b + (xs.length : Int)*e)
      (walk (p + alt xs) (xs.map (fun y => 2*y)))
      (walk (q + alt ys) (ys.map (fun y => 2*y))) := by
  induction hn generalizing p q b with
  | nil => exact .nil
  | @cons u v xs ys lo hi tail ih =>
    have suffix := alt_stability tail
    simp only [Int.neg_mul] at suffix
    simp only [List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul,
               List.map_cons, alt, walk]
    apply Near.cons
    · omega
    · omega
    · have hbudget : b + ((xs.length : Int)*e + e) =
            (b+e) + (xs.length : Int)*e := by omega
      have hp : 2*u-(p+(u-alt xs)) = (u-p)+alt xs := by omega
      have hq : 2*v-(q+(v-alt ys)) = (v-q)+alt ys := by omega
      rw [hbudget, hp, hq]
      apply ih
      constructor <;> omega

/-- 同一个 n*e 界对线性时间解码器的每一个双倍输出坐标成立。 -/
theorem odd_all_coordinates {e a : Int} {xs obs : List Int}
    (ho : xs.length % 2 = 0) (hn : Near e obs (encode a a xs)) :
    Near ((obs.length : Int)*e) (decode2 obs) ((a :: xs).map (fun t => 2*t)) := by
  have r := walk_stability hn 0 0 0 (by constructor <;> omega)
  simp only [Int.zero_add] at r
  change Near ((obs.length : Int)*e) (decode2 obs) (decode2 (encode a a xs)) at r
  rwa [decode2_odd _ _ ho] at r

#print axioms odd_all_coordinates
#print axioms decode2_odd
#print axioms odd_unique
#print axioms even_ambiguous
#print axioms calibrated_unique
#print axioms odd_noise_bound
#print axioms odd_bound_attained

#eval decode2 [5, 8, 7]
#eval encode 3 3 [5,4,2]
#eval encode 4 4 [4,5,1]
end RingTomography
