import Fast0
import Fast1
import Fast2
import Fast3
import Fast4
import Fast5
import Fast6
import Fast7
import Fast8
import Fast9
import Fast10
import Fast11
import Fast12
import Fast13
import Fast14
import Fast15
import Fast16
import Fast17
import Fast18
import Fast19
import Fast20
import Fast21
import Fast22
import Fast23
import Fast24
import Fast25
import Fast26
import Fast27
import Fast28
import Fast29
import Fast30
import Fast31
import Fast32
import Fast33
import Fast34
import Fast35
import Fast36
import Fast37
import Fast38
import Fast39
import Fast40
import Fast41
import Fast42
import Fast43
import Fast44
import Fast45
import Fast46
import Fast47
import Fast48
import Fast49
import Fast50
namespace SevenProof
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem heavy_checked : check heavy=true := by
  apply check_rows heavy_trace
  simp only [heavyXs,List.all_cons,List.all_nil,Bool.true_and,
    fast_40,fast_42,fast_43,fast_44,fast_45,fast_46,fast_47,fast_48,fast_49,fast_50,fast_51,fast_52,fast_53,fast_54,fast_55,fast_56,fast_57,fast_58,fast_59,fast_60,fast_61,fast_62,fast_63,fast_64,fast_65,fast_66,fast_67,fast_68,fast_69,fast_70,fast_71,fast_72,fast_73,fast_74,fast_75,fast_76,fast_77,fast_78,fast_79,fast_80,fast_81,fast_82,fast_83,fast_84,fast_85,fast_86,fast_88,fast_89,fast_91,fast_168,fast_170,fast_171,fast_172,fast_173,fast_174,fast_175,fast_176,fast_177,fast_178,fast_179,fast_180,fast_181,fast_182,fast_183,fast_184,fast_185,fast_186,fast_187,fast_188,fast_189,fast_190,fast_191,fast_192,fast_193,fast_194,fast_195,fast_196,fast_197,fast_198,fast_199,fast_200,fast_201,fast_202,fast_203,fast_204,fast_205,fast_206,fast_207,fast_208,fast_209,fast_210,fast_211,fast_212,fast_213,fast_214,fast_215,fast_216,fast_217,fast_218,fast_219,fast_220,fast_221,fast_222,fast_223,fast_224,fast_225,fast_226,fast_227,fast_228,fast_229,fast_230,fast_231,fast_232,fast_233,fast_234,fast_235,fast_236,fast_237,fast_238,fast_239,fast_240,fast_241,fast_242,fast_243,fast_244,fast_245,fast_246,fast_247,fast_248,fast_249,fast_250,fast_251,fast_252,fast_253,fast_254,fast_255,fast_256,fast_257,fast_258,fast_259,fast_260,fast_261,fast_262,fast_263,fast_264,fast_265,fast_266,fast_267,fast_268,fast_269,fast_270,fast_271,fast_272,fast_273,fast_274,fast_275,fast_276,fast_277,fast_278,fast_279,fast_280,fast_281,fast_282,fast_283,fast_284,fast_286,fast_287,fast_288,fast_289,fast_290,fast_291,fast_292,fast_293,fast_294,fast_295,fast_296,fast_297,fast_298,fast_299,fast_300,fast_301,fast_302,fast_303,fast_304,fast_305,fast_306,fast_307,fast_308,fast_309,fast_310,fast_311,fast_312,fast_313,fast_314,fast_315,fast_316,fast_317,fast_318,fast_319,fast_320,fast_321,fast_322,fast_323,fast_324,fast_325,fast_326,fast_327,fast_328,fast_329,fast_330,fast_331,fast_332,fast_333,fast_334,fast_335,fast_336,fast_337,fast_338,fast_339,fast_340,fast_341,fast_342,fast_343,fast_344,fast_345,fast_346,fast_347,fast_348,fast_349,fast_350,fast_351,fast_352,fast_353,fast_354,fast_355,fast_356,fast_357,fast_358,fast_359,fast_360,fast_361,fast_362,fast_363,fast_364,fast_365,fast_366,fast_367,fast_368,fast_369,fast_370,fast_371,fast_372,fast_373,fast_374,fast_375,fast_376,fast_377,fast_378,fast_379,fast_380,fast_381,fast_382,fast_383,fast_384,fast_385,fast_386,fast_387,fast_388,fast_389,fast_390,fast_391,fast_392,fast_393,fast_394,fast_395,fast_396,fast_397,fast_398,fast_399,fast_400,fast_401,fast_402,fast_403,fast_404,fast_405,fast_406,fast_407,fast_408,fast_409,fast_410,fast_411,fast_412,fast_413,fast_414,fast_415,fast_416,fast_417,fast_418,fast_419,fast_420,fast_421,fast_422,fast_490,fast_492,fast_496,fast_498,fast_499,fast_501,fast_502,fast_503,fast_504,fast_505,fast_506,fast_507,fast_508,fast_509,fast_511,fast_512,fast_513,fast_514,fast_515,fast_516,fast_517,fast_518,fast_519,fast_520,fast_521,fast_522,fast_523,fast_524,fast_525,fast_526,fast_527,fast_528,fast_529,fast_530,fast_531,fast_532,fast_533,fast_534,fast_535,fast_536,fast_537,fast_538,fast_539,fast_540,fast_541,fast_542,fast_543,fast_544,fast_545,fast_546,fast_547,fast_548,fast_627,fast_629,fast_630,fast_632,fast_633,fast_634,fast_635,fast_636,fast_637,fast_638,fast_639,fast_640,fast_641,fast_642,fast_643,fast_644,fast_645,fast_646,fast_647,fast_648,fast_649,fast_650,fast_651,fast_652,fast_653,fast_654,fast_655,fast_656,fast_657,fast_658,fast_659,fast_660,fast_661,fast_662,fast_663,fast_664,fast_665,fast_666,fast_667,fast_668,fast_669,fast_670,fast_671,fast_672,fast_673,fast_674,fast_675,fast_676,fast_678] 
def afterHeavy := pending.erase heavy
theorem afterHeavy_count : afterHeavy.length=159 := by decide
theorem forced_afterHeavy (cert : ∀ k∈afterHeavy, check k=true)
    {l : List Nat} (nd : l.Nodup) (len : l.length=11) (hm : 718∈l)
    (pos : ∀ z∈l, 0<z) (cap : ∀ z∈l, z≤718)
    (overlap : (Lower.seed.filter l.contains).length=7) (ds : (sums l).Nodup) :
    148∈l ∧ 296∈l ∧ 592∈l := by
  apply forced_of_pending _ nd len hm pos cap overlap ds
  intro k hk
  by_cases e : k=heavy
  · simpa [e] using heavy_checked
  · exact cert k ((List.mem_erase_of_ne e).mpr hk)
#print axioms heavy_checked
#print axioms afterHeavy_count
#print axioms forced_afterHeavy
end SevenProof
