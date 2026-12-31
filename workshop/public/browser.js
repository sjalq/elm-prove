// The Elm programs own the interface, course, progress and proof protocol.
// These ports connect them to a file URL, browser storage and a worker.
(() => {
    const key = "elm-prove.workshop.v1";
    let saved = "";
    let storage = true;
    try {
        saved = localStorage.getItem(key) || "";
    } catch {
        storage = false;
    }

    const { ports } = Elm.Workshop.init({
        node: document.getElementById("app"),
        flags: {
            hash: location.hash,
            saved,
            storage,
            width: window.innerWidth,
            dark: matchMedia("(prefers-color-scheme: dark)").matches,
            seed: Math.floor(Math.random() * 2147483647)
        }
    });

    ports.store.subscribe(progress => {
        try {
            localStorage.setItem(key, JSON.stringify(progress));
        } catch {
            ports.storageError.send(null);
        }
    });

    history.scrollRestoration = "manual";
    window.addEventListener("hashchange", () => ports.addressChanged.send(location.hash));
    const get = id => document.getElementById(id);
    const show = element => {
        for (let parent = element; parent; parent = parent.parentElement) {
            if (parent.tagName === "DETAILS") parent.open = true;
        }
    };

    let lastMenu = false;
    let frame;
    ports.display.subscribe(({ url, title, night, part, dialog, menu }) => {
        document.title = title;
        document.documentElement.dataset.color = night ? "night" : "day";
        if (url && location.hash !== url) history.pushState(null, "", url);
        cancelAnimationFrame(frame);
        frame = requestAnimationFrame(() => {
            const modal = get("dialog");
            if (dialog) {
                if (!modal.open) modal.showModal();
                modal.scrollTop = 0;
                get("find")?.focus();
            } else if (modal.open) {
                modal.close();
            }
            if (part) {
                const target = get(part);
                const article = get("lesson");
                article.focus({ preventScroll: true });
                if (target) {
                    show(target);
                    target.scrollIntoView({ block: "start" });
                } else {
                    window.scrollTo(0, 0);
                }
            }
            if (part || menu) {
                const active = document.querySelector("#outline [aria-current]");
                if (active) {
                    show(active);
                    const index = get("outline");
                    const row = active.getBoundingClientRect();
                    const area = index.getBoundingClientRect();
                    if (row.bottom > area.bottom - 20 || row.top < area.top + 15) {
                        index.scrollTop += row.top - area.top - area.height / 3;
                    }
                }
            }
            if (menu !== lastMenu) {
                if (!part) document.querySelector(menu ? ".closer" : ".opener")?.focus();
                lastMenu = menu;
            }
        });
    });
    ports.focus.subscribe(id => requestAnimationFrame(() => {
        const element = get(id);
        if (!element) return;
        show(element);
        (element.querySelector("a.study") || element).focus({ preventScroll: true });
        const box = element.getBoundingClientRect();
        if (id === "lesson") window.scrollTo(0, 0);
        else if (box.bottom > innerHeight - 32 || box.top < 0) {
            element.scrollIntoView({ block: box.height > innerHeight / 2 ? "start" : "center" });
        }
    }));
    document.addEventListener("scroll", event => {
        const input = event.target;
        if (input.tagName !== "TEXTAREA") return;
        const ink = input.previousElementSibling;
        if (ink) {
            ink.scrollTop = input.scrollTop;
            ink.scrollLeft = input.scrollLeft;
        }
    }, true);

    let worker;
    function stop() {
        worker?.terminate();
        worker = null;
    }
    ports.stop.subscribe(stop);
    ports.check.subscribe(({token, request}) => {
        function fail(error) {
            stop();
            ports.checked.send({token, report: null, error: String(error || "The checker stopped unexpectedly.")});
        }
        try {
            if (!worker) {
                const source = new Blob([get("checker").textContent], {type: "text/javascript"});
                const url = URL.createObjectURL(source);
                try {
                    worker = new Worker(url);
                } finally {
                    URL.revokeObjectURL(url);
                }
            }
            worker.onmessage = event => ports.checked.send({token, report: event.data, error: ""});
            worker.onmessageerror = () => fail("The browser could not read the checker’s reply.");
            worker.onerror = event => fail(event.message);
            worker.postMessage(request);
        } catch (error) {
            fail(error);
        }
    });
})();

